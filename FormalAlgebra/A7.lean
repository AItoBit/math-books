import Math3.A7

/-!
# Commutative algebra — formal edition

Prime ideals and localization reveal local features of a ring. Follow these constructions toward questions about dimension, decomposition and the geometry of polynomial equations.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A7 Chapter 1: Prime ideals and the spectrum

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch01PrimeSpectrum.lean) · 27 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 1 of A7 Commutative Algebra. The prime spectrum is Mathlib's
`PrimeSpectrum A`. A point `p` of it holds the prime ideal `p.asIdeal`. The closed set `V(I)` is
`PrimeSpectrum.zeroLocus I`, the open set `D(f)` is `PrimeSpectrum.basicOpen f`, and the ideal
`I(Y)` is `PrimeSpectrum.vanishingIdeal Y`.

All the labelled statements of the chapter are stated here. The parts of the statements that are
not stated are named in the docstring of each declaration.

```text
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Math3.Core

 

namespace Math3.A7

open PrimeSpectrum TopologicalSpace

universe u v

variable {A : Type u} [CommRing A]

 

 

@[book "def:prsp-spectrum"]
abbrev PrspSpectrum (A : Type u) [CommRing A] : Type u := PrimeSpectrum A

 

theorem prsp_vanishes_iff (p : PrimeSpectrum A) (f : A) :
    algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)) (Ideal.Quotient.mk p.asIdeal f) = 0 ↔
      f ∈ p.asIdeal := by
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

 

@[book "def:prsp-nilradical"]
abbrev prspNilradical (A : Type u) [CommRing A] : Ideal A := nilradical A

 
theorem prsp_mem_nilradical (f : A) : f ∈ prspNilradical A ↔ IsNilpotent f := mem_nilradical

 

@[book "thm:prsp-nilradical"]
theorem prsp_nilradical_eq (A : Type u) [CommRing A] :
    (prspNilradical A = ⨅ p : PrimeSpectrum A, p.asIdeal) ∧
      ∀ f : A, (∀ p : PrimeSpectrum A, f ∈ p.asIdeal) ↔ IsNilpotent f := by
  have h : prspNilradical A = ⨅ p : PrimeSpectrum A, p.asIdeal := PrimeSpectrum.nilradical_eq_iInf
  refine ⟨h, fun f => ?_⟩
  rw [← mem_nilradical, show nilradical A = _ from h, Submodule.mem_iInf]

 

@[book "def:prsp-radical"]
abbrev prspRadical (I : Ideal A) : Ideal A := I.radical

 

theorem prsp_mem_radical (I : Ideal A) (f : A) :
    f ∈ prspRadical I ↔ ∃ n : ℕ, 1 ≤ n ∧ f ^ n ∈ I := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.le_add_left 1 n, by rw [pow_succ]; exact I.mul_mem_right f hn⟩
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩

 

@[book "cor:prsp-radical-primes"]
theorem prsp_radical_eq (I : Ideal A) : prspRadical I = sInf {J : Ideal A | I ≤ J ∧ J.IsPrime} :=
  Ideal.radical_eq_sInf I

 

@[book "def:prsp-reduced"]
abbrev PrspReduced (A : Type u) [CommRing A] : Prop := IsReduced A

 
theorem prsp_reduced_iff : PrspReduced A ↔ prspNilradical A = ⊥ := nilradical_eq_bot_iff.symm

 

@[book "def:prsp-reduced"]
abbrev PrspRadicalIdeal (I : Ideal A) : Prop := I.IsRadical

 
theorem prsp_radicalIdeal_iff (I : Ideal A) : PrspRadicalIdeal I ↔ prspRadical I = I :=
  Ideal.radical_eq_iff.symm

 

 

@[book "prop:prsp-closed-sets"]
theorem prsp_closed_sets {ι : Type v} (I J : Ideal A) (K : ι → Ideal A) :
    (zeroLocus ((⊥ : Ideal A) : Set A) = Set.univ ∧ zeroLocus ((⊤ : Ideal A) : Set A) = ∅) ∧
      zeroLocus ((⨆ i, K i : Ideal A) : Set A) = ⋂ i, zeroLocus (K i : Set A) ∧
      (zeroLocus ((I * J : Ideal A) : Set A) = zeroLocus (I : Set A) ∪ zeroLocus (J : Set A) ∧
        zeroLocus ((I ⊓ J : Ideal A) : Set A) = zeroLocus (I : Set A) ∪ zeroLocus (J : Set A)) ∧
      (I ≤ J → zeroLocus (J : Set A) ⊆ zeroLocus (I : Set A)) :=
  ⟨⟨zeroLocus_bot, zeroLocus_empty_iff_eq_top.mpr rfl⟩, zeroLocus_iSup K,
    ⟨zeroLocus_mul I J, zeroLocus_inf I J⟩, fun h => zeroLocus_anti_mono_ideal h⟩

 

@[book "def:prsp-zariski"]
abbrev prspZariski (A : Type u) [CommRing A] : TopologicalSpace (PrimeSpectrum A) :=
  PrimeSpectrum.zariskiTopology

 
theorem prsp_isClosed_iff (Z : Set (PrimeSpectrum A)) :
    @IsClosed _ (prspZariski A) Z ↔ ∃ I : Ideal A, Z = zeroLocus (I : Set A) :=
  isClosed_iff_zeroLocus_ideal Z

 

@[book "prop:prsp-quasi-compact"]
theorem prsp_quasi_compact {ι : Type v} (U : ι → Set (PrimeSpectrum A)) (hU : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = Set.univ) : ∃ t : Finset ι, ⋃ i ∈ t, U i = Set.univ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hc.symm.subset
  exact ⟨t, Set.univ_subset_iff.mp ht⟩

 

@[book "prop:prsp-functorial"]
theorem prsp_functorial {B : Type v} [CommRing B] (φ : A →+* B) (I : Ideal A) (f : A) :
    (Continuous (comap φ) ∧
      comap φ ⁻¹' zeroLocus (I : Set A) = zeroLocus (I.map φ : Set B) ∧
      comap φ ⁻¹' (basicOpen f : Set (PrimeSpectrum A)) = basicOpen (φ f)) ∧
      Topology.IsClosedEmbedding (comap (Ideal.Quotient.mk I)) ∧
      Set.range (comap (Ideal.Quotient.mk I)) = zeroLocus (I : Set A) := by
  refine ⟨⟨continuous_comap φ, ?_, ?_⟩,
    isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, ?_⟩
  · rw [preimage_comap_zeroLocus, Ideal.map, zeroLocus_span]
  · ext q
    simp
  · rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

 

 

@[book "thm:prsp-correspondence"]
theorem prsp_correspondence (A : Type u) [CommRing A] :
    (∀ I : Ideal A, vanishingIdeal (zeroLocus (I : Set A)) = I.radical) ∧
      (∀ Y : Set (PrimeSpectrum A), zeroLocus (vanishingIdeal Y : Set A) = closure Y) ∧
      (∀ I : Ideal A, I.IsRadical → vanishingIdeal (zeroLocus (I : Set A)) = I) ∧
      (∀ Z : Set (PrimeSpectrum A), IsClosed Z →
        (vanishingIdeal Z).IsRadical ∧ zeroLocus (vanishingIdeal Z : Set A) = Z) ∧
      (∀ I J : Ideal A, I.IsRadical → (zeroLocus (I : Set A) ⊆ zeroLocus (J : Set A) ↔ J ≤ I)) ∧
      ∀ Y Z : Set (PrimeSpectrum A), IsClosed Z →
        (Y ⊆ Z ↔ vanishingIdeal Z ≤ vanishingIdeal Y) := by
  refine ⟨vanishingIdeal_zeroLocus_eq_radical, zeroLocus_vanishingIdeal_eq_closure,
    fun I hI => by rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical],
    fun Z hZ => ⟨isRadical_vanishingIdeal Z, by
      rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]⟩, fun I J hI => ?_,
    fun Y Z hZ => vanishingIdeal_anti_mono_iff hZ⟩
  rw [zeroLocus_subset_zeroLocus_iff, hI.radical]

 

@[book "prop:prsp-idempotents"]
theorem prsp_idempotents (A : Type u) [CommRing A] :
    (∀ e : A, IsIdempotentElem e → IsClopen (zeroLocus ({1 - e} : Set A))) ∧
      (∀ Z : Set (PrimeSpectrum A), IsClopen Z →
        ∃! e : A, IsIdempotentElem e ∧ Z = zeroLocus ({1 - e} : Set A)) ∧
      (Nontrivial A → (ConnectedSpace (PrimeSpectrum A) ↔
        ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)) := by
  have key : ∀ e : A, IsIdempotentElem e →
      zeroLocus ({1 - e} : Set A) = (basicOpen e : Set (PrimeSpectrum A)) := fun e he =>
    (basicOpen_eq_zeroLocus_of_isIdempotentElem e he).symm
  have uniq : ∀ e f : A, IsIdempotentElem e → IsIdempotentElem f →
      (basicOpen e : Set (PrimeSpectrum A)) = basicOpen f → e = f := fun e f he hf h => by
    have h' : isIdempotentElemEquivClopens (⟨e, he⟩ : {e : A // IsIdempotentElem e}) =
        isIdempotentElemEquivClopens ⟨f, hf⟩ := Clopens.ext h
    exact congrArg Subtype.val (isIdempotentElemEquivClopens.injective h')
  refine ⟨fun e he => ?_, fun Z hZ => ?_, fun _ => ⟨fun hc e he => ?_, fun h => ?_⟩⟩
  · rw [key e he]
    exact PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hZ
    refine ⟨e, ⟨he, (key e he).symm⟩, fun f hf => ?_⟩
    exact uniq f e hf.1 he (((key f hf.1).symm.trans hf.2.symm))
  · rcases _root_.isClopen_iff.mp (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h | h
    · exact Or.inl (uniq e 0 he IsIdempotentElem.zero (by rw [h]; simp))
    · exact Or.inr (uniq e 1 he IsIdempotentElem.one (by rw [h]; simp))
  · refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun Z hZ => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hZ
    rcases h e he with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

 

 

@[book "def:prsp-irreducible"]
abbrev PrspIrreducible (X : Type u) [TopologicalSpace X] : Prop := IrreducibleSpace X

 

theorem prsp_irreducible_iff (X : Type u) [TopologicalSpace X] :
    PrspIrreducible X ↔ Nonempty X ∧
      ∀ F G : Set X, IsClosed F → IsClosed G → F ∪ G = Set.univ → F = Set.univ ∨ G = Set.univ := by
  rw [PrspIrreducible, irreducibleSpace_def, IsIrreducible,
    isPreirreducible_iff_isClosed_union_isClosed, Set.top_eq_univ, ← Set.nonempty_iff_univ_nonempty]
  simp only [Set.univ_subset_iff]

 

@[book "def:prsp-irreducible"]
abbrev prspComponents (X : Type u) [TopologicalSpace X] : Set (Set X) := irreducibleComponents X

 

@[book "def:prsp-generic-point"]
abbrev PrspGenericPoint {X : Type u} [TopologicalSpace X] (z : X) (Z : Set X) : Prop :=
  IsGenericPoint z Z

 

@[book "thm:prsp-irreducible"]
theorem prsp_irreducible_closed (A : Type u) [CommRing A] :
    (∀ Z : Set (PrimeSpectrum A), IsClosed Z →
      (IsIrreducible Z ↔ ∃ p : PrimeSpectrum A, Z = zeroLocus (p.asIdeal : Set A))) ∧
      (∀ p : PrimeSpectrum A, vanishingIdeal (zeroLocus (p.asIdeal : Set A)) = p.asIdeal ∧
        ∀ q : PrimeSpectrum A, IsGenericPoint q (zeroLocus (p.asIdeal : Set A)) ↔ q = p) ∧
      Set.BijOn (fun p : PrimeSpectrum A => zeroLocus (p.asIdeal : Set A)) Set.univ
        {Z | IsClosed Z ∧ IsIrreducible Z} := by
  have h1 : ∀ Z : Set (PrimeSpectrum A), IsClosed Z →
      (IsIrreducible Z ↔ ∃ p : PrimeSpectrum A, Z = zeroLocus (p.asIdeal : Set A)) := by
    intro Z hZ
    rw [isIrreducible_iff_vanishingIdeal_isPrime]
    constructor
    · intro h
      exact ⟨⟨_, h⟩, by
        change Z = zeroLocus (vanishingIdeal Z : Set A)
        rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]⟩
    · rintro ⟨p, rfl⟩
      rw [vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
      exact p.isPrime
  have h2 : ∀ p : PrimeSpectrum A, vanishingIdeal (zeroLocus (p.asIdeal : Set A)) = p.asIdeal :=
    fun p => by rw [vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
  have h3 : ∀ p q : PrimeSpectrum A,
      zeroLocus (q.asIdeal : Set A) = zeroLocus (p.asIdeal : Set A) → q = p := fun p q h =>
    PrimeSpectrum.ext (by rw [← h2 q, h, h2 p])
  refine ⟨h1, fun p => ⟨h2 p, fun q => ?_⟩, fun p _ => ?_, fun p _ q _ h => h3 q p h, ?_⟩
  · rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
    exact ⟨h3 p q, fun h => by rw [h]⟩
  · exact ⟨isClosed_zeroLocus _, (h1 _ (isClosed_zeroLocus _)).mpr ⟨p, rfl⟩⟩
  · rintro Z ⟨hZ, hi⟩
    obtain ⟨p, rfl⟩ := (h1 Z hZ).mp hi
    exact ⟨p, Set.mem_univ p, rfl⟩

 

@[book "prop:prsp-minimal-exist"]
theorem prsp_minimal_exist (I p : Ideal A) [p.IsPrime] :
    (I ≤ p → ∃ q ∈ I.minimalPrimes, q ≤ p) ∧ ∃ q ∈ minimalPrimes A, q ≤ p :=
  ⟨fun h => Ideal.exists_minimalPrimes_le h, Ideal.exists_minimalPrimes_le bot_le⟩

 

@[book "cor:prsp-minimal-components"]
theorem prsp_minimal_components (I : Ideal A) :
    irreducibleComponents (PrimeSpectrum A) =
        (fun p : Ideal A => zeroLocus (p : Set A)) '' minimalPrimes A ∧
      (∀ p : PrimeSpectrum A, p.asIdeal ∈ minimalPrimes A ↔
        ∃ Z ∈ irreducibleComponents (PrimeSpectrum A), IsGenericPoint p Z) ∧
      {Z | Maximal (fun s : Set (PrimeSpectrum A) => IsIrreducible s ∧ s ⊆ zeroLocus (I : Set A)) Z}
        = (fun p : Ideal A => zeroLocus (p : Set A)) '' I.minimalPrimes := by
  have h1 := (zeroLocus_minimalPrimes A).symm
  refine ⟨h1, fun p => ⟨fun hp => ⟨zeroLocus (p.asIdeal : Set A), ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [h1]
    exact ⟨p.asIdeal, hp, rfl⟩
  · exact ((prsp_irreducible_closed A).2.1 p).2 p |>.mpr rfl
  · rintro ⟨Z, hZ, hp⟩
    rw [h1] at hZ
    obtain ⟨q, hq, rfl⟩ := hZ
    have := ((prsp_irreducible_closed A).2.1 ⟨q, hq.1.1⟩).2 p |>.mp hp
    rw [this]
    exact hq
  · ext Z
    constructor
    · rintro ⟨⟨hi, hs⟩, hm⟩
      have hc : closure Z ⊆ zeroLocus (I : Set A) :=
        closure_minimal hs (isClosed_zeroLocus _)
      have hZ : IsClosed Z := isClosed_of_closure_subset (hm ⟨hi.closure, hc⟩ subset_closure)
      obtain ⟨p, rfl⟩ := ((prsp_irreducible_closed A).1 Z hZ).mp hi
      have hIp : I ≤ p.asIdeal := hs (show p.asIdeal ≤ p.asIdeal from le_rfl)
      refine ⟨p.asIdeal, ⟨⟨p.isPrime, hIp⟩, fun q hq hqp => ?_⟩, rfl⟩
      have h := hm (y := zeroLocus (q : Set A))
        ⟨((prsp_irreducible_closed A).1 _ (isClosed_zeroLocus _)).mpr ⟨⟨q, hq.1⟩, rfl⟩,
          zeroLocus_anti_mono_ideal hq.2⟩ (zeroLocus_anti_mono_ideal hqp)
      exact h (show q ≤ (⟨q, hq.1⟩ : PrimeSpectrum A).asIdeal from le_rfl)
    · rintro ⟨p, hp, rfl⟩
      have hpp : p.IsPrime := hp.1.1
      refine ⟨⟨((prsp_irreducible_closed A).1 _ (isClosed_zeroLocus _)).mpr ⟨⟨p, hpp⟩, rfl⟩,
        zeroLocus_anti_mono_ideal hp.1.2⟩, ?_⟩
      rintro Y ⟨hY, hYs⟩ hle
      have hY' : (vanishingIdeal Y).IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hY
      have h2 : I ≤ vanishingIdeal Y := by
        intro f hf
        rw [mem_vanishingIdeal]
        exact fun q hq => hYs hq hf
      have h3 : vanishingIdeal Y ≤ p := by
        have := vanishingIdeal_anti_mono hle
        rwa [vanishingIdeal_zeroLocus_eq_radical, hpp.radical] at this
      have h4 : p ≤ vanishingIdeal Y := hp.2 ⟨hY', h2⟩ h3
      exact fun q hq f hf => (mem_vanishingIdeal Y f).mp (h4 hf) q hq

 

 

@[book "def:prsp-noetherian-space"]
abbrev PrspNoetherianSpace (X : Type u) [TopologicalSpace X] : Prop := NoetherianSpace X

 

theorem prsp_noetherian_iff (X : Type u) [TopologicalSpace X] :
    PrspNoetherianSpace X ↔
      ∀ F : ℕ → Closeds X, Antitone F → ∃ n, ∀ m, n ≤ m → F n = F m := by
  have h : NoetherianSpace X ↔ WellFoundedLT (Closeds X) := (noetherianSpace_tfae X).out 1 2
  rw [PrspNoetherianSpace, h, ← wellFoundedGT_dual_iff,
    wellFoundedGT_iff_monotone_chain_condition]
  exact ⟨fun h F hF => h ⟨F, hF⟩, fun h F => h F F.monotone⟩

 

@[book "prop:prsp-noetherian-space"]
theorem prsp_noetherianSpace (A : Type u) [CommRing A] [IsNoetherianRing A] :
    PrspNoetherianSpace (PrimeSpectrum A) := inferInstance

 

@[book "thm:prsp-components"]
theorem prsp_components (X : Type u) [TopologicalSpace X] [NoetherianSpace X] :
    (∃ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) ∧ ⋃ Z ∈ S, Z = Set.univ) ∧
      ∀ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) → ⋃ Z ∈ S, Z = Set.univ →
        (∀ Z ∈ S, ∀ Y ∈ S, Z ⊆ Y → Z = Y) → (S : Set (Set X)) = irreducibleComponents X := by
  have big : ∀ S : Finset (Set X), (∀ Z ∈ S, IsClosed Z ∧ IsIrreducible Z) →
      ⋃ Z ∈ S, Z = Set.univ → ∀ Y : Set X, IsIrreducible Y → ∃ Z ∈ S, Y ⊆ Z := by
    intro S hS hU Y hY
    refine (isIrreducible_iff_sUnion_isClosed.mp hY) S (fun Z hZ => (hS Z hZ).1) ?_
    rw [Set.sUnion_eq_biUnion]
    simp only [Finset.mem_coe]
    rw [hU]
    exact Set.subset_univ Y
  refine ⟨?_, fun S hS hU hn => ?_⟩
  · have hf := NoetherianSpace.finite_irreducibleComponents (α := X)
    refine ⟨hf.toFinset, fun Z hZ => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hZ
      exact ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZ.1⟩
    · refine Set.eq_univ_of_forall fun x => ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
      exact ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        mem_irreducibleComponent⟩
  · ext Z
    constructor
    · intro hZ
      refine ⟨(hS Z hZ).2, fun Y hY hle => ?_⟩
      obtain ⟨W, hW, hYW⟩ := big S hS hU Y hY
      rw [hn Z hZ W hW (hle.trans hYW)]
      exact hYW
    · intro hZ
      obtain ⟨W, hW, hZW⟩ := big S hS hU Z hZ.1
      rw [Set.Subset.antisymm hZW (hZ.2 (hS W hW).2 hZW)]
      exact hW

 

 

@[book "def:prsp-chain"]
abbrev PrspChain (A : Type u) [CommRing A] : Type u := LTSeries (PrimeSpectrum A)

 

@[book "def:prsp-krull-dimension"]
noncomputable abbrev prspDim (A : Type u) [CommRing A] : WithBot ℕ∞ := ringKrullDim A

 

theorem prsp_dim_eq (A : Type u) [CommRing A] :
    (prspDim A = ⨆ c : PrspChain A, (c.length : WithBot ℕ∞)) ∧ (Subsingleton A → prspDim A = ⊥) :=
  ⟨rfl, fun _ => ringKrullDim_eq_bot_of_subsingleton⟩

 

@[book "def:prsp-height"]
noncomputable abbrev prspHeight (p : PrimeSpectrum A) : ℕ∞ := Order.height p

 

theorem prsp_height_eq (p : PrimeSpectrum A) :
    (prspHeight p = ⨆ (c : PrspChain A) (_ : c.last = p), (c.length : ℕ∞)) ∧
      prspHeight p = p.asIdeal.height :=
  ⟨Order.height_eq_iSup_last_eq p, (PrimeSpectrum.height_eq_orderHeight p).symm⟩

 
@[book "prop:prsp-dim-zx"]
theorem prsp_dim_int_polynomial : prspDim (Polynomial ℤ) = 2 := by
  rw [prspDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

 

@[book "prop:prsp-height-dim"]
theorem prsp_height_add_dim_le (p : PrimeSpectrum A) :
    (prspHeight p : WithBot ℕ∞) + prspDim (A ⧸ p.asIdeal) ≤ prspDim A := by
  have h : prspDim (A ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
    rw [prspDim, ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    rfl
  have : Nonempty (PrimeSpectrum A) := ⟨p⟩
  rw [h, prspDim, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p

end Math3.A7
```
-/

/-!
## A7 Chapter 2: Localization

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch02Localization.lean) · 26 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 2 of A7 Commutative Algebra. The ring `S⁻¹A` is Mathlib's
`Localization S` for a submonoid `S` of `A`, and the fraction `a / s` is `Localization.mk a s`. The
module `S⁻¹M` is `LocalizedModule S M`. The ring `A_p` is `Localization.AtPrime p`, that is, the
localization at the submonoid `p.primeCompl`.

The proposition that Fitting ideals count local generators is stated in the module of Chapter 12
(`flt_fitting_generators`), where the Fitting ideals are defined.

```text
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Support
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

open PrimeSpectrum TensorProduct

universe u v w

variable {A : Type u} [CommRing A]

 

 

@[book "def:lclz-localization"]
abbrev LclzLocalization (S : Submonoid A) : Type u := Localization S

 

theorem lclz_mk_eq_iff (S : Submonoid A) (a b : A) (s t : S) :
    Localization.mk a s = Localization.mk b t ↔ ∃ u ∈ S, u * (a * t - b * s) = 0 := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by linear_combination hc⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, by linear_combination h⟩

 
theorem lclz_add_mul (S : Submonoid A) (a b : A) (s t : S) :
    (Localization.mk a s + Localization.mk b t = Localization.mk (a * t + b * s) (s * t) ∧
      Localization.mk a s * Localization.mk b t = Localization.mk (a * b) (s * t)) ∧
      algebraMap A (Localization S) a = Localization.mk a 1 := by
  refine ⟨⟨?_, Localization.mk_mul a b s t⟩, (Localization.mk_one_eq_algebraMap a).symm⟩
  rw [Localization.add_mk]
  congr 1
  ring

 

@[book "thm:lclz-universal"]
theorem lclz_universal {B : Type v} [CommRing B] (S : Submonoid A) (φ : A →+* B)
    (h : ∀ s ∈ S, IsUnit (φ s)) :
    (∃! ψ : Localization S →+* B, ψ.comp (algebraMap A (Localization S)) = φ) ∧
      ∀ ψ : Localization S →+* B, ψ.comp (algebraMap A (Localization S)) = φ →
        ∀ (a : A) (s : S), ψ (Localization.mk a s) * φ s = φ a := by
  refine ⟨⟨IsLocalization.lift (M := S) fun s => h s s.2, ?_, fun ψ hψ => ?_⟩, fun ψ hψ a s => ?_⟩
  · exact IsLocalization.lift_comp _
  · refine IsLocalization.ringHom_ext S ?_
    rw [IsLocalization.lift_comp, hψ]
  · rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec]

 

@[book "def:lclz-away"]
abbrev LclzAway (f : A) : Type u := Localization.Away f

 
theorem lclz_away_surj (f : A) (x : LclzAway f) :
    ∃ (a : A) (n : ℕ), x = Localization.mk a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
  induction x using Localization.induction_on with
  | H y =>
    obtain ⟨a, ⟨_, n, rfl⟩⟩ := y
    exact ⟨a, n, rfl⟩

 

@[book "prop:lclz-away-quotient"]
theorem lclz_away_quotient (f : A) :
    ∃ e : AdjoinRoot (Polynomial.C f * Polynomial.X - 1) ≃ₐ[A] Localization.Away f,
      e (AdjoinRoot.root _) = Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) := by
  refine ⟨(Localization.awayEquivAdjoin f).symm, ?_⟩
  set e := (Localization.awayEquivAdjoin f).symm
  have h1 : algebraMap A (Localization.Away f) f * e (AdjoinRoot.root _) = 1 := by
    rw [← e.commutes, ← map_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.root_isInv, map_one]
  have h2 : algebraMap A (Localization.Away f) f *
      Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) = 1 := by
    rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
    exact IsLocalization.mk'_self _ _
  calc e (AdjoinRoot.root _)
      = e (AdjoinRoot.root _) * (algebraMap A (Localization.Away f) f *
          Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f)) := by rw [h2, mul_one]
    _ = algebraMap A (Localization.Away f) f * e (AdjoinRoot.root _) *
          Localization.mk 1 (⟨f, 1, pow_one f⟩ : Submonoid.powers f) := by ring
    _ = _ := by rw [h1, one_mul]

 

@[book "def:lclz-at-prime"]
abbrev LclzAtPrime (p : Ideal A) [p.IsPrime] : Type u := Localization.AtPrime p

 
theorem lclz_atPrime_surj (p : Ideal A) [p.IsPrime] (x : LclzAtPrime p) :
    ∃ (a s : A) (hs : s ∉ p), x = Localization.mk a ⟨s, hs⟩ := by
  induction x using Localization.induction_on with
  | H y => exact ⟨y.1, y.2, y.2.2, rfl⟩

 

@[book "prop:lclz-z12"]
theorem lclz_z12 :
    (∃ p : PrimeSpectrum (ZMod 12), p.asIdeal = Ideal.span {2} ∧
      Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod 4)) ∧
      ∃ p : PrimeSpectrum (ZMod 12), p.asIdeal = Ideal.span {3} ∧
        Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod 3) := by
  have key : ∀ (n : ℕ) [NeZero n] (f : ZMod 12 →+* ZMod n) (p : PrimeSpectrum (ZMod 12)),
      Function.Surjective f → (∀ s, s ∉ p.asIdeal → IsUnit (f s)) →
      (∀ a, f a = 0 → ∃ s, s ∉ p.asIdeal ∧ s * a = 0) →
      Nonempty (Localization.AtPrime p.asIdeal ≃+* ZMod n) := by
    intro n _ f p hs hu hk
    let : Algebra (ZMod 12) (ZMod n) := f.toAlgebra
    have : IsLocalization.AtPrime (ZMod n) p.asIdeal :=
      { map_units := fun s => hu s s.2
        surj := fun z => by
          obtain ⟨a, ha⟩ := hs z
          exact ⟨(a, 1), by rw [OneMemClass.coe_one, map_one, mul_one]; exact ha.symm⟩
        exists_of_eq := fun {a b} hab => by
          obtain ⟨s, hs, h⟩ := hk (a - b) (by rw [map_sub, sub_eq_zero]; exact hab)
          exact ⟨⟨s, hs⟩, by linear_combination h⟩ }
    exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (ZMod n)).toRingEquiv⟩
  have h2 : RingHom.ker (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2)) = Ideal.span {2} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    revert a
    decide
  have h3 : RingHom.ker (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3)) = Ideal.span {3} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    revert a
    decide
  have u4 : ∀ s, ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) s ≠ 0 →
      IsUnit (ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) s) := by
    decide
  have k4 : ∀ a, ZMod.castHom (show 4 ∣ 12 by norm_num) (ZMod 4) a = 0 →
      ∃ s, ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2) s ≠ 0 ∧ s * a = 0 := by
    decide
  have u3 : ∀ s, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s ≠ 0 →
      IsUnit (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s) := by
    decide
  have k3 : ∀ a, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) a = 0 →
      ∃ s, ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3) s ≠ 0 ∧ s * a = 0 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨⟨⟨_, RingHom.ker_isPrime (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2))⟩, h2, ?_⟩,
    ⟨⟨_, RingHom.ker_isPrime (ZMod.castHom (show 3 ∣ 12 by norm_num) (ZMod 3))⟩, h3, ?_⟩⟩
  · exact key 4 (ZMod.castHom (by norm_num) (ZMod 4)) _ (ZMod.castHom_surjective _) u4 k4
  · exact key 3 (ZMod.castHom (by norm_num) (ZMod 3)) _ (ZMod.castHom_surjective _) u3 k3

 

 

@[book "def:lclz-extended-contracted"]
abbrev lclzExtended {B : Type v} [CommRing B] (φ : A →+* B) (I : Ideal A) : Ideal B := I.map φ

 

@[book "def:lclz-extended-contracted"]
abbrev lclzContracted {B : Type v} [CommRing B] (φ : A →+* B) (J : Ideal B) : Ideal A := J.comap φ

 

@[book "lem:lclz-ideals"]
theorem lclz_ideals (S : Submonoid A) :
    (∀ J : Ideal (Localization S),
      lclzExtended (algebraMap A (Localization S)) (lclzContracted (algebraMap A _) J) = J) ∧
      ∀ I : Ideal A, lclzExtended (algebraMap A (Localization S)) I = ⊤ ↔
        ((I : Set A) ∩ S).Nonempty := by
  refine ⟨fun J => IsLocalization.map_under S (Localization S) J, fun I => ?_⟩
  have h := IsLocalization.map_algebraMap_ne_top_iff_disjoint S (Localization S) I
  rw [← not_iff_not, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
    disjoint_comm]
  exact h

 

@[book "thm:lclz-prime-correspondence"]
theorem lclz_prime_correspondence (S : Submonoid A) :
    ∃ e : {p : Ideal A // p.IsPrime ∧ Disjoint (S : Set A) p} ≃o
        {q : Ideal (Localization S) // q.IsPrime},
      (∀ p, (e p : Ideal (Localization S)) = lclzExtended (algebraMap A _) p) ∧
        ∀ q, (e.symm q : Ideal A) = lclzContracted (algebraMap A (Localization S)) q :=
  ⟨(IsLocalization.orderIsoOfPrime S (Localization S)).symm, fun _ => rfl, fun _ => rfl⟩

 

@[book "prop:lclz-local"]
theorem lclz_local (p : Ideal A) [p.IsPrime] :
    IsLocalRing (LclzAtPrime p) ∧
      IsLocalRing.maximalIdeal (LclzAtPrime p) = lclzExtended (algebraMap A (LclzAtPrime p)) p ∧
      ∀ x : LclzAtPrime p, x ∈ IsLocalRing.maximalIdeal (LclzAtPrime p) ↔
        ∃ a ∈ p, ∃ s : p.primeCompl, x = Localization.mk a s := by
  refine ⟨inferInstance, Localization.AtPrime.map_eq_maximalIdeal.symm, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    exact ⟨a, (IsLocalization.AtPrime.mk'_mem_maximal_iff _ p a s).mp hx, s,
      (Localization.mk_eq_mk'_apply a s).symm⟩
  · rintro ⟨a, ha, s, rfl⟩
    rw [Localization.mk_eq_mk'_apply]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff _ p a s).mpr ha

 

@[book "prop:lclz-height"]
theorem lclz_height (p : PrimeSpectrum A) :
    (prspHeight p : WithBot ℕ∞) = prspDim (LclzAtPrime p.asIdeal) := by
  rw [prspDim, IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, (prsp_height_eq p).2]

 

 

@[book "prop:lclz-operations"]
theorem lclz_operations {M : Type v} [AddCommGroup M] [Module A M] (S : Submonoid A)
    (N P : Submodule A M) (I : Ideal A) :
    (N ⊔ P).localized S = N.localized S ⊔ P.localized S ∧
      (N ⊓ P).localized S = N.localized S ⊓ P.localized S ∧
      Nonempty (LocalizedModule S (M ⧸ N) ≃ₗ[Localization S]
        LocalizedModule S M ⧸ N.localized S) ∧
      I.radical.map (algebraMap A (Localization S)) =
        (I.map (algebraMap A (Localization S))).radical :=
  ⟨(Submodule.localized'gi (Localization S) S (LocalizedModule.mkLinearMap S M)).gc.l_sup,
    Submodule.localized'_inf _ S _ N P, ⟨(localizedQuotientEquiv S N).symm⟩,
    IsLocalization.map_radical S (Localization S) I⟩

 

@[book "prop:lclz-noetherian"]
theorem lclz_noetherian [IsNoetherianRing A] (S : Submonoid A) :
    IsNoetherianRing (Localization S) :=
  IsLocalization.isNoetherianRing S (Localization S) inferInstance

 

 

@[book "def:lclz-local-property"]
def LclzLocalProperty (P : ∀ (A : Type u) [CommRing A], Prop) : Prop :=
  ∀ (A : Type u) [CommRing A], P A ↔ ∀ (p : Ideal A) [p.IsPrime], P (Localization.AtPrime p)

 

@[book "prop:lclz-exact-local"]
theorem lclz_exact_local {L M N : Type v} [AddCommGroup L] [Module A L] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    [Subsingleton M, ∀ (p : Ideal A) [p.IsPrime], Subsingleton (LocalizedModule p.primeCompl M),
      ∀ (p : Ideal A) [p.IsMaximal], Subsingleton (LocalizedModule p.primeCompl M)].TFAE ∧
    [Function.Injective f,
      ∀ (p : Ideal A) [p.IsPrime], Function.Injective (LocalizedModule.map p.primeCompl f),
      ∀ (p : Ideal A) [p.IsMaximal],
        Function.Injective (LocalizedModule.map p.primeCompl f)].TFAE ∧
    [Function.Surjective f,
      ∀ (p : Ideal A) [p.IsPrime], Function.Surjective (LocalizedModule.map p.primeCompl f),
      ∀ (p : Ideal A) [p.IsMaximal],
        Function.Surjective (LocalizedModule.map p.primeCompl f)].TFAE ∧
    [Function.Exact f g,
      ∀ (p : Ideal A) [p.IsPrime],
        Function.Exact (LocalizedModule.map p.primeCompl f) (LocalizedModule.map p.primeCompl g),
      ∀ (p : Ideal A) [p.IsMaximal], Function.Exact (LocalizedModule.map p.primeCompl f)
        (LocalizedModule.map p.primeCompl g)].TFAE := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · tfae_have 1 → 2 := fun h p _ => by
      refine ⟨fun x y => ?_⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        induction y using LocalizedModule.induction_on with
        | h m' s' =>
          rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
            LocalizedModule.zero_mk]
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => Module.subsingleton_of_localization_maximal
      (fun P _ => LocalizedModule P.primeCompl M)
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M) h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_injective p.primeCompl f h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => injective_of_localized_maximal f h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_surjective p.primeCompl f h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => surjective_of_localized_maximal f h
    tfae_finish
  · tfae_have 1 → 2 := fun h p _ => LocalizedModule.map_exact p.primeCompl f g h
    tfae_have 2 → 3 := fun h p _ => h p
    tfae_have 3 → 1 := fun h => exact_of_localized_maximal f g h
    tfae_finish

 

@[book "prop:lclz-reduced-local"]
theorem lclz_reduced_local :
    LclzLocalProperty.{u} (fun A _ => PrspReduced A) ∧
      ∀ (A : Type u) [CommRing A],
        (∀ (m : Ideal A) [m.IsMaximal], PrspReduced (Localization.AtPrime m)) → PrspReduced A := by
  have h : ∀ (A : Type u) [CommRing A],
      (∀ (m : Ideal A) [m.IsMaximal], PrspReduced (Localization.AtPrime m)) → PrspReduced A :=
    fun A _ h => isReduced_ofLocalizationMaximal A fun J hJ => h J
  exact ⟨fun A _ => ⟨fun _ p _ => inferInstance, fun h' => h A fun m _ => h' m⟩, h⟩

 

 

@[book "def:lclz-annihilator"]
abbrev lclzAnnihilator (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] :
    Ideal A := Module.annihilator A M

 

@[book "def:lclz-support"]
abbrev lclzSupport (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] :
    Set (PrimeSpectrum A) := Module.support A M

 

@[book "thm:lclz-support"]
theorem lclz_support (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    lclzSupport A M = zeroLocus (lclzAnnihilator A M : Set A) ∧ IsClosed (lclzSupport A M) := by
  have h : lclzSupport A M = zeroLocus (lclzAnnihilator A M : Set A) := Module.support_eq_zeroLocus
  exact ⟨h, h ▸ isClosed_zeroLocus _⟩

 

@[book "prop:lclz-support-exact"]
theorem lclz_support_exact {M' : Type v} {M : Type w} {M'' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup M] [Module A M] [AddCommGroup M''] [Module A M''] (f : M' →ₗ[A] M)
    (g : M →ₗ[A] M'') (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : lclzSupport A M = lclzSupport A M' ∪ lclzSupport A M'' :=
  Module.support_of_exact hfg hf hg

 

 

@[book "def:lclz-residue-field"]
abbrev LclzResidueField (p : Ideal A) [p.IsPrime] : Type u := p.ResidueField

 

@[book "def:lclz-fibre"]
abbrev lclzFibre {B : Type v} [CommRing B] (φ : A →+* B) (p : PrimeSpectrum A) :
    Set (PrimeSpectrum B) := comap φ ⁻¹' {p}

 

@[book "thm:lclz-fibre"]
theorem lclz_fibre (B : Type v) [CommRing B] [Algebra A B] (p : PrimeSpectrum A) :
    ∃ e : PrimeSpectrum (LclzResidueField p.asIdeal ⊗[A] B) ≃o lclzFibre (algebraMap A B) p,
      ∀ q, (e q : PrimeSpectrum B) = comap
        (Algebra.TensorProduct.includeRight : B →ₐ[A] LclzResidueField p.asIdeal ⊗[A] B).toRingHom
        q :=
  ⟨(preimageOrderIsoFiber A B p).symm, fun _ => rfl⟩

 

 

theorem lclz_generators_local (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (⊤ : Submodule R M).spanFinrank = Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (M ⧸ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) ∧
      ∀ s : Set M, Submodule.span R s = ⊤ ↔
        Submodule.span (R ⧸ IsLocalRing.maximalIdeal R)
          ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ '' s) = ⊤ := by
  set m := IsLocalRing.maximalIdeal R
  constructor
  · rw [IsLocalRing.spanFinrank_eq_finrank_quotient ⊤ Module.Finite.fg_top]
    let e : ((⊤ : Submodule R M) ⧸ m • (⊤ : Submodule R (⊤ : Submodule R M))) ≃ₗ[R]
        M ⧸ m • (⊤ : Submodule R M) :=
      Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
        rw [Submodule.map_smul'']
        congr 1
        rw [Submodule.map_top, LinearEquiv.range])
    exact (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).finrank_eq
  · intro s
    have h1 : Submodule.span (R ⧸ m) ((m • (⊤ : Submodule R M)).mkQ '' s) = ⊤ ↔
        (Submodule.span R s).map (m • (⊤ : Submodule R M)).mkQ = ⊤ := by
      rw [← Submodule.restrictScalars_eq_top_iff R, Submodule.restrictScalars_span R (R ⧸ m)
        Ideal.Quotient.mk_surjective, Submodule.map_span]
    rw [h1]
    constructor
    · intro h
      rw [h, Submodule.map_top, Submodule.range_mkQ]
    · intro h
      have h2 : (⊤ : Submodule R M) ≤ Submodule.span R s ⊔ m • ⊤ := by
        have h3 := congrArg (Submodule.comap (m • (⊤ : Submodule R M)).mkQ) h
        rw [Submodule.comap_map_mkQ, Submodule.comap_top] at h3
        rw [sup_comm, h3]
      exact top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge h2)

 

@[book "prop:lclz-generators"]
theorem lclz_generators (p : Ideal A) [p.IsPrime] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    let m := IsLocalRing.maximalIdeal (LclzAtPrime p)
    let Mp := LocalizedModule p.primeCompl M
    (⊤ : Submodule (LclzAtPrime p) Mp).spanFinrank =
        Module.finrank (LclzAtPrime p ⧸ m) (Mp ⧸ m • (⊤ : Submodule (LclzAtPrime p) Mp)) ∧
      ∀ s : Set Mp, Submodule.span (LclzAtPrime p) s = ⊤ ↔
        Submodule.span (LclzAtPrime p ⧸ m)
          ((m • (⊤ : Submodule (LclzAtPrime p) Mp)).mkQ '' s) = ⊤ :=
  lclz_generators_local (LclzAtPrime p) (LocalizedModule p.primeCompl M)

 

@[book "cor:lclz-support-tensor"]
theorem lclz_support_tensor (M : Type v) (N : Type w) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module.Finite A N] :
    lclzSupport A (M ⊗[A] N) = lclzSupport A M ∩ lclzSupport A N := by
  ext p
  let k := p.asIdeal.ResidueField
  have e := TensorProduct.AlgebraTensorModule.distribBaseChange A k M N
  rw [Set.mem_inter_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  constructor
  · intro h
    have h' : Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := e.symm.toEquiv.nontrivial
    constructor
    · by_contra hM
      have := not_nontrivial_iff_subsingleton.mp hM
      exact not_subsingleton ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) inferInstance
    · by_contra hN
      have := not_nontrivial_iff_subsingleton.mp hN
      exact not_subsingleton ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) inferInstance
  · rintro ⟨hM, hN⟩
    have : Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := inferInstance
    exact e.toEquiv.nontrivial

end Math3.A7
```
-/

/-!
## A7 Chapter 3: Noetherian and Artinian rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch03NoetherianArtinian.lean) · 16 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 3 of A7 Commutative Algebra. A Noetherian ring is Mathlib's
`IsNoetherianRing A` and an Artinian ring is `IsArtinianRing A`. The length of a module `M` over
`A` is `Module.length A M`, a natural number or `⊤`. The maximal ideals of `A` are the points of
the type `MaximalSpectrum A`, which is finite for an Artinian ring.

All numbered definitions and statements of the chapter are stated here.

```text
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

open PrimeSpectrum

universe u v

variable {A : Type u} [CommRing A]

 

 

@[book "prop:nart-stability"]
theorem nart_stability (A : Type u) [CommRing A] [IsNoetherianRing A] :
    ((∀ I : Ideal A, IsNoetherianRing (A ⧸ I)) ∧
      ∀ S : Submonoid A, IsNoetherianRing (Localization S)) ∧
      (∀ (B : Type v) [CommRing B] [Algebra A B], Algebra.FiniteType A B → IsNoetherianRing B) ∧
        ∀ (A' : Type v) [CommRing A'], IsNoetherianRing A' → IsNoetherianRing (A × A') :=
  ⟨⟨fun _ => inferInstance, fun S => IsLocalization.isNoetherianRing S _ inferInstance⟩,
    fun B _ _ _ => Algebra.FiniteType.isNoetherianRing A B, fun _ _ _ => inferInstance⟩

 

@[book "def:nart-noetherian-induction"]
def NartInductionStep (P : Ideal A → Prop) : Prop :=
  ∀ I : Ideal A, (∀ J : Ideal A, I < J → P J) → P I

 

@[book "prop:nart-noetherian-induction"]
theorem nart_noetherian_induction [IsNoetherianRing A] {P : Ideal A → Prop}
    (h : NartInductionStep P) (I : Ideal A) : P I :=
  IsNoetherian.induction (R := A) (M := A) (P := P) h I

 

@[book "prop:nart-radical-power"]
theorem nart_radical_power [IsNoetherianRing A] (I : Ideal A) :
    (∃ N, 1 ≤ N ∧ prspRadical I ^ N ≤ I) ∧ IsNilpotent (prspNilradical A) := by
  obtain ⟨n, hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  exact ⟨⟨n + 1, by lia, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩,
    IsNoetherianRing.isNilpotent_nilradical A⟩

 

@[book "thm:nart-cohen"]
theorem nart_cohen : IsNoetherianRing A ↔ ∀ p : Ideal A, p.IsPrime → p.FG :=
  ⟨fun _ p _ => IsNoetherian.noetherian p, IsNoetherianRing.of_prime⟩

 

@[book "prop:nart-principal-primes"]
theorem nart_principal_primes (h : ∀ p : Ideal A, p.IsPrime → ∃ a, p = Ideal.span {a})
    (I : Ideal A) : ∃ a, I = Ideal.span {a} :=
  have := IsPrincipalIdealRing.of_prime fun p hp => ⟨h p hp⟩
  (IsPrincipalIdealRing.principal I).principal

 

 

@[book "prop:nart-primes-maximal"]
theorem nart_primes_maximal (A : Type u) [CommRing A] [IsArtinianRing A] :
    (∀ p : Ideal A, p.IsPrime → p.IsMaximal) ∧ (Nontrivial A → prspDim A = 0) :=
  ⟨Ring.krullDimLE_zero_iff.mp inferInstance,
    fun _ => ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance⟩

 

@[book "prop:nart-finite-maximal"]
theorem nart_finite_maximal (A : Type u) [CommRing A] [IsArtinianRing A] :
    {m : Ideal A | m.IsMaximal}.Finite :=
  (Set.finite_range (MaximalSpectrum.asIdeal (R := A))).subset fun m hm => ⟨⟨m, hm⟩, rfl⟩

 

@[book "cor:nart-artinian-radical"]
theorem nart_artinian_radical (A : Type u) [CommRing A] [IsArtinianRing A]
    [Fintype (MaximalSpectrum A)] :
    (prspNilradical A = ⨅ m : MaximalSpectrum A, m.asIdeal) ∧ IsNilpotent (prspNilradical A) ∧
      ∃ N, 1 ≤ N ∧ (∏ m : MaximalSpectrum A, m.asIdeal) ^ N = 0 := by
  have h : prspNilradical A = ⨅ m : MaximalSpectrum A, m.asIdeal := by
    rw [prspNilradical, nilradical_eq_sInf]
    refine le_antisymm (le_iInf fun m => sInf_le m.isMaximal.isPrime) (le_sInf fun p hp => ?_)
    exact iInf_le (fun m : MaximalSpectrum A => m.asIdeal)
      ⟨p, (nart_primes_maximal A).1 p hp⟩
  have hn : IsNilpotent (prspNilradical A) := IsArtinianRing.isNilpotent_nilradical A
  refine ⟨h, hn, ?_⟩
  obtain ⟨n, hn⟩ := hn
  refine ⟨n + 1, by lia, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff] at *
  calc (∏ m : MaximalSpectrum A, m.asIdeal) ^ (n + 1)
      ≤ (∏ m : MaximalSpectrum A, m.asIdeal) ^ n := Ideal.pow_le_pow_right n.le_succ
    _ ≤ prspNilradical A ^ n := by
        refine Ideal.pow_right_mono ?_ n
        rw [h]
        exact le_iInf fun m => Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ m))
    _ ≤ ⊥ := hn

 

@[book "lem:nart-chain-length"]
theorem nart_chain_length {n : ℕ} (m : Fin n → Ideal A) (hm : ∀ i, (m i).IsMaximal)
    (h : ∏ i, m i = 0) :
    (IsNoetherianRing A ↔ IsArtinianRing A) ∧ (IsNoetherianRing A → Module.length A A ≠ ⊤) := by
  have h0 : Ring.KrullDimLE 0 A := by
    refine Ring.krullDimLE_zero_iff.mpr fun p hp => ?_
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_le hp).mp (h.le.trans bot_le : ∏ i, m i ≤ p)
    exact (hm i).eq_of_le hp.ne_top hi ▸ hm i
  have h1 : IsNoetherianRing A ↔ IsArtinianRing A :=
    ⟨fun _ => isArtinianRing_iff_krullDimLE_zero.mpr h0, fun _ => inferInstance⟩
  exact ⟨h1, fun hA => have := h1.mp hA; Module.length_ne_top⟩

 

@[book "thm:nart-akizuki"]
theorem nart_akizuki :
    (IsArtinianRing A ↔ IsNoetherianRing A ∧ ∀ p : Ideal A, p.IsPrime → p.IsMaximal) ∧
      (Nontrivial A → ((∀ p : Ideal A, p.IsPrime → p.IsMaximal) ↔ prspDim A = 0)) := by
  refine ⟨?_, fun _ => ?_⟩
  · rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  · rw [← Ring.krullDimLE_zero_iff]
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero

 

section Structure

variable {ι : Type v} {B : ι → Type u} [∀ j, CommRing (B j)]

 

private theorem nart_exists_idem (e : A ≃+* Π j, B j) (j : ι) :
    ∃ c : A, e c j = 1 ∧ ∀ i, i ≠ j → e c i = 0 := by
  classical
  refine ⟨e.symm (Pi.single j 1), by simp, fun i hi => by simp [hi]⟩

 

private theorem nart_factor (e : A ≃+* Π j, B j) (j : ι) [IsLocalRing (B j)] :
    let f : A →+* B j := (Pi.evalRingHom B j).comp e.toRingHom
    Nonempty (B j ≃+*
      Localization.AtPrime ((IsLocalRing.maximalIdeal (B j)).comap f)) := by
  intro f
  let : Algebra A (B j) := f.toAlgebra
  have hf : ∀ a, algebraMap A (B j) a = e a j := fun _ => rfl
  obtain ⟨c, hc, hc'⟩ := nart_exists_idem e j
  set p := (IsLocalRing.maximalIdeal (B j)).comap f with hp
  have hmem : ∀ a, a ∈ p ↔ ¬ IsUnit (e a j) := fun a => Iff.rfl
  have : IsLocalization p.primeCompl (B j) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
    · exact not_not.mp fun h => y.2 ((hmem _).mpr h)
    · classical
      refine ⟨(e.symm (Pi.single j z), 1), ?_⟩
      simp [hf]
    · refine ⟨⟨c, fun h => (hmem c).mp h (hc ▸ isUnit_one)⟩, e.injective (funext fun i => ?_)⟩
      by_cases hi : i = j
      · subst hi
        simpa [hc, hf] using hab
      · simp [hc' i hi]
  exact ⟨(IsLocalization.algEquiv p.primeCompl (B j) (Localization.AtPrime p)).toRingEquiv⟩

 
theorem nart_structure_unique [Finite ι] (e : A ≃+* Π j, B j) [∀ j, IsLocalRing (B j)] :
    ∃ σ : ι ≃ MaximalSpectrum A,
      ∀ j, Nonempty (B j ≃+* Localization.AtPrime (σ j).asIdeal) := by
  let f (j : ι) : A →+* B j := (Pi.evalRingHom B j).comp e.toRingHom
  have hf : ∀ j, Function.Surjective (f j) := fun j =>
    (Function.surjective_eval j).comp e.surjective
  let m (j : ι) : MaximalSpectrum A :=
    ⟨(IsLocalRing.maximalIdeal (B j)).comap (f j), Ideal.comap_isMaximal_of_surjective _ (hf j)⟩
  have hmem : ∀ j a, a ∈ (m j).asIdeal ↔ ¬ IsUnit (e a j) := fun _ _ => Iff.rfl
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hc, hc'⟩ := nart_exists_idem e i
    have h1 : c ∈ (m j).asIdeal := by
      rw [hmem, hc' j (Ne.symm hne)]
      exact not_isUnit_zero
    rw [← hij, hmem, hc] at h1
    exact h1 isUnit_one
  have hsurj : Function.Surjective m := by
    classical
    intro q
    have := Fintype.ofFinite ι
    have hsum : ∑ j, e.symm (Pi.single j (1 : B j)) = 1 := by
      rw [← map_sum, ← map_one e.symm]
      congr 1
      exact Finset.univ_sum_single (1 : Π j, B j)
    obtain ⟨j, hj⟩ : ∃ j, e.symm (Pi.single j (1 : B j)) ∉ q.asIdeal := by
      by_contra h
      push Not at h
      exact q.isMaximal.ne_top
        ((Ideal.eq_top_iff_one _).mpr (hsum ▸ Ideal.sum_mem _ fun j _ => h j))
    refine ⟨j, MaximalSpectrum.ext (q.isMaximal.eq_of_le (m j).isMaximal.ne_top ?_).symm⟩
    intro a ha
    rw [hmem]
    rintro ⟨u, hu⟩
    refine hj ?_
    have : e.symm (Pi.single j (1 : B j)) = a * e.symm (Pi.single j (↑u⁻¹ : B j)) := by
      apply e.injective
      funext i
      by_cases hi : i = j
      · subst hi
        simp [← hu]
      · simp [hi]
    exact this ▸ Ideal.mul_mem_right _ _ ha
  exact ⟨Equiv.ofBijective m ⟨hinj, hsurj⟩, fun j => nart_factor e j⟩

end Structure

 

@[book "thm:nart-structure"]
theorem nart_structure (A : Type u) [CommRing A] [IsArtinianRing A] :
    (Function.Bijective (MaximalSpectrum.toPiLocalization A) ∧
      ∀ m : MaximalSpectrum A, IsArtinianRing (Localization.AtPrime m.asIdeal) ∧
        IsLocalRing (Localization.AtPrime m.asIdeal)) ∧
      ∀ (s : ℕ) (B : Fin s → Type u) [∀ j, CommRing (B j)] [∀ j, IsLocalRing (B j)],
        (A ≃+* Π j, B j) → ∃ σ : Fin s ≃ MaximalSpectrum A,
          ∀ j, Nonempty (B j ≃+* Localization.AtPrime (σ j).asIdeal) :=
  ⟨⟨(MaximalSpectrum.toPiLocalizationEquiv A).bijective, fun _ => ⟨inferInstance, inferInstance⟩⟩,
    fun _ _ _ _ e => nart_structure_unique e⟩

 

 

@[book "def:nart-artinian-local"]
def NartArtinianLocal (A : Type u) [CommRing A] : Prop := IsArtinianRing A ∧ IsLocalRing A

open IsLocalRing in
 
private theorem nart_length_step (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (i : ℕ) :
    Module.length A ↥(maximalIdeal A ^ i) = Module.length A ↥(maximalIdeal A ^ (i + 1)) +
      (Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ∞) := by
  set m := maximalIdeal A
  set N : Submodule A ↥(m ^ i) := m • ⊤ with hN
  have h1 := Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
    N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
  have h2 : N.map (Submodule.subtype (m ^ i)) = m ^ (i + 1) := by
    rw [hN, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, pow_succ']
    rfl
  have h3 : Module.length A N = Module.length A ↥(m ^ (i + 1)) := by
    rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype (m ^ i)) N).length_eq, h2]
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have h4 : Module.length A (↥(m ^ i) ⧸ N) = Module.length (A ⧸ m) (↥(m ^ i) ⧸ N) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  have h5 : Module.Finite (A ⧸ m) (↥(m ^ i) ⧸ N) := Module.Finite.of_restrictScalars_finite A _ _
  rw [h1, h3, h4, Module.length_eq_finrank]

open IsLocalRing in
 

@[book "prop:nart-local-length"]
theorem nart_local_length (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    ((∃ n, maximalIdeal A ^ n = ⊥) ∧
      ∀ i, Module.Finite (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i)))) ∧
      ∀ n, maximalIdeal A ^ n = ⊥ → Module.length A A =
        ((∑ i ∈ Finset.range n, Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
          (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ) : ℕ∞) := by
  refine ⟨⟨(isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance,
    fun i => Module.Finite.of_restrictScalars_finite A _ _⟩, fun n hn => ?_⟩
  have key : ∀ j, Module.length A A = Module.length A ↥(maximalIdeal A ^ j) +
      ((∑ i ∈ Finset.range j, Module.finrank (A ⧸ maximalIdeal A) (↥(maximalIdeal A ^ i) ⧸
        (maximalIdeal A • ⊤ : Submodule A ↥(maximalIdeal A ^ i))) : ℕ) : ℕ∞) := by
    intro j
    induction j with
    | zero =>
      rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, pow_zero, Ideal.one_eq_top]
      exact Submodule.topEquiv.length_eq.symm
    | succ j ih =>
      rw [ih, nart_length_step A j, Finset.sum_range_succ, Nat.cast_add]
      ring
  rw [key n, hn, Module.length_bot, zero_add]

 

private theorem nart_length_field (k : Type v) [Field k] (B : Type u) [CommRing B] [Algebra k B]
    [IsLocalRing B] [Module.Finite k (IsLocalRing.ResidueField B)] :
    Module.length k B =
      Module.length B B * (Module.finrank k (IsLocalRing.ResidueField B) : ℕ∞) := by
  have h : Module.length k (IsLocalRing.ResidueField B) =
      Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField B) :=
    Module.length_eq_of_surjective IsLocalRing.residue_surjective
  rw [IsLocalRing.length_restrictScalars k B B, ← h, Module.length_eq_finrank]

 

@[book "prop:nart-finite-algebra"]
theorem nart_finite_algebra (k : Type v) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    [Module.Finite k A] [Fintype (MaximalSpectrum A)] :
    IsArtinianRing A ∧
      ((Module.finrank k A : ℕ∞) = ∑ m : MaximalSpectrum A,
        Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
          (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞)) ∧
        Fintype.card (MaximalSpectrum A) ≤ Module.finrank k A := by
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hterm : ∀ m : MaximalSpectrum A, Module.length k (Localization.AtPrime m.asIdeal) =
      Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
        (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞) := by
    intro m
    let e : (A ⧸ m.asIdeal) ≃ₗ[k] m.asIdeal.ResidueField :=
      ((AlgEquiv.ofBijective (Algebra.ofId (A ⧸ m.asIdeal) m.asIdeal.ResidueField)
        m.asIdeal.bijective_algebraMap_quotient_residueField).restrictScalars k).toLinearEquiv
    have : Module.Finite k m.asIdeal.ResidueField := Module.Finite.equiv e
    rw [nart_length_field k, e.finrank_eq]
  have hsum : (Module.finrank k A : ℕ∞) = ∑ m : MaximalSpectrum A,
      Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
        (Module.finrank k (A ⧸ m.asIdeal) : ℕ∞) := by
    rw [← Module.length_eq_finrank,
      ((MaximalSpectrum.toPiLocalizationEquiv A).restrictScalars k).toLinearEquiv.length_eq,
      Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun m _ => hterm m
  refine ⟨hA, hsum, ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), hsum, Fintype.card, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 : 0 < Module.finrank k (A ⧸ m.asIdeal) := Module.finrank_pos
  rw [Nat.cast_one]
  exact one_le_mul (Order.one_le_iff_pos.mpr Module.length_pos) (by exact_mod_cast h1)

 

@[book "cor:nart-discrete"]
theorem nart_discrete (A : Type u) [CommRing A] [IsNoetherianRing A] :
    List.TFAE [IsArtinianRing A,
      Finite (PrimeSpectrum A) ∧ ∀ p : PrimeSpectrum A, p.asIdeal.IsMaximal,
      Finite (PrimeSpectrum A) ∧ DiscreteTopology (PrimeSpectrum A)] := by
  tfae_have 1 → 3 := fun _ =>
    have : Finite (PrimeSpectrum A) := inferInstance
    ⟨this, discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨this, inferInstance⟩⟩
  tfae_have 3 → 2 := fun ⟨h, h'⟩ =>
    ⟨h, fun p => Ring.krullDimLE_zero_iff.mp
      (discreteTopology_iff_finite_and_krullDimLE_zero.mp h').2 _ p.isPrime⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ =>
    isArtinianRing_iff_krullDimLE_zero.mpr (Ring.krullDimLE_zero_iff.mpr fun p hp => h ⟨p, hp⟩)
  tfae_finish

end Math3.A7
```
-/

/-!
## A7 Chapter 4: Primary decomposition

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch04PrimaryDecomposition.lean) · 27 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 4 of A7 Commutative Algebra. A primary ideal is Mathlib's
`Ideal.IsPrimary`, and an ideal `q` is `p`-primary when `q.IsPrimary` and `q.radical = p`. The
quotient `(q : x)` is `q.colon {x}`. A primary decomposition of an ideal `I` is a finite set `t` of
primary ideals whose intersection `t.inf id` is `I`.

All numbered definitions and statements of the chapter are stated here.

```text
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

open PrimeSpectrum Submodule

universe u v w

variable {A : Type u} [CommRing A]

 

 
def PdecPrimaryTo (p q : Ideal A) : Prop := q.IsPrimary ∧ q.radical = p

 

@[book "lem:pdec-colon-primary"]
theorem pdec_colon_primary {p q : Ideal A} (hq : PdecPrimaryTo p q) (x : A) :
    ((x ∈ q → q.colon {x} = ⊤) ∧ (x ∉ q → PdecPrimaryTo p (q.colon {x}))) ∧
      (x ∉ p → q.colon {x} = q) := by
  obtain ⟨hq, rfl⟩ := hq
  have hq' := Ideal.isPrimary_iff.mp hq
  refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩
  · rw [Ideal.eq_top_iff_one, mem_colon_singleton, one_smul]
    exact hx
  · have hr : (q.colon {x}).radical = q.radical := by
      rw [hq.radical_colon_singleton_of_notMem hx, Submodule.colon_univ]
    refine ⟨Ideal.isPrimary_iff.mpr ⟨fun h => hx ?_, fun {a b} hab => ?_⟩, hr⟩
    · simpa using (Ideal.eq_top_iff_one _).mp h
    · rw [hr]
      rw [mem_colon_singleton, smul_eq_mul] at hab ⊢
      exact hq'.2 (by rwa [mul_right_comm] at hab)
  · ext a
    rw [mem_colon_singleton, smul_eq_mul]
    exact ⟨fun h => (hq'.2 h).resolve_right hx, fun h => q.mul_mem_right x h⟩

 

@[book "lem:pdec-intersection"]
theorem pdec_intersection {ι : Type v} [Finite ι] [Nonempty ι] {p : Ideal A} {q : ι → Ideal A}
    (hq : ∀ i, PdecPrimaryTo p (q i)) : PdecPrimaryTo p (⨅ i, q i) := by
  have := Fintype.ofFinite ι
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : ∀ ⦃j⦄, j ∈ Finset.univ → (q j).radical = (q i).radical := fun j _ => by
    rw [(hq j).2, (hq i).2]
  rw [← Finset.inf_univ_eq_iInf]
  exact ⟨Ideal.isPrimary_finsetInf (Finset.mem_univ i) (fun j _ => (hq j).1) h,
    (Ideal.radical_finset_inf (Finset.mem_univ i) h).trans (hq i).2⟩

 

@[book "prop:pdec-maximal-radical"]
theorem pdec_maximal_radical {m : Ideal A} (hm : m.IsMaximal) :
    (∀ q : Ideal A, q.radical = m → PdecPrimaryTo m q) ∧
      ∀ n, 1 ≤ n → PdecPrimaryTo m (m ^ n) := by
  have h : ∀ q : Ideal A, q.radical = m → PdecPrimaryTo m q := fun q hq =>
    ⟨Ideal.isPrimary_of_isMaximal_radical (hq ▸ hm), hq⟩
  refine ⟨h, fun n hn => h _ ?_⟩
  rw [Ideal.radical_pow m (by lia), hm.isPrime.radical]

 

section Cone

open MvPolynomial

variable (k : Type u) [Field k]

 
abbrev PdecCone : Type u :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 0 * X 1 - X 2 ^ 2 : MvPolynomial (Fin 3) k)}

variable {k}

 
noncomputable def pdecVar (i : Fin 3) : PdecCone k := Ideal.Quotient.mk _ (X i)

private theorem pdec_rel : (pdecVar 0 * pdecVar 1 : PdecCone k) = pdecVar 2 ^ 2 := by
  rw [← sub_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

 
private noncomputable def pdecEval {R : Type u} [CommRing R] [Algebra k R] (a : Fin 3 → R)
    (h : a 0 * a 1 = a 2 ^ 2) : PdecCone k →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval a) fun x hx => by
    have : Ideal.span {(X 0 * X 1 - X 2 ^ 2 : MvPolynomial (Fin 3) k)} ≤
        RingHom.ker (aeval (R := k) a) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [h]
    exact this hx

private theorem pdecEval_var {R : Type u} [CommRing R] [Algebra k R] (a : Fin 3 → R)
    (h : a 0 * a 1 = a 2 ^ 2) (i : Fin 3) : pdecEval (k := k) a h (pdecVar i) = a i := by
  change aeval a (X i) = a i
  simp

 
private theorem pdec_normal (f : PdecCone k) : ∃ (α β : Polynomial k) (c : PdecCone k),
    f = Polynomial.aeval (pdecVar 1) α + Polynomial.aeval (pdecVar 1) β * pdecVar 2 +
      c * pdecVar 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, 0, 0, ?_⟩
    rw [Polynomial.aeval_C, map_zero, zero_mul, zero_mul, add_zero, add_zero]
    rfl
  | add f g hf hg =>
    obtain ⟨a, b, c, hf⟩ := hf
    obtain ⟨a', b', c', hg⟩ := hg
    refine ⟨a + a', b + b', c + c', ?_⟩
    rw [map_add, map_add, map_add, hf, hg]
    ring
  | mul_X f i hf =>
    obtain ⟨a, b, c, hf⟩ := hf
    have hX : Ideal.Quotient.mk _ (f * X i) = Ideal.Quotient.mk _ f * (pdecVar i : PdecCone k) :=
      map_mul _ _ _
    rw [hX, hf]
    fin_cases i
    · refine ⟨0, 0, Polynomial.aeval (pdecVar 1) a +
        Polynomial.aeval (pdecVar 1) b * pdecVar 2 + c * pdecVar 0, ?_⟩
      simp
    · refine ⟨a * Polynomial.X, b * Polynomial.X, c * pdecVar 1, ?_⟩
      simp only [map_mul, Polynomial.aeval_X, Fin.mk_one]
      ring
    · refine ⟨0, a, Polynomial.aeval (pdecVar 1) b * pdecVar 1 + c * pdecVar 2, ?_⟩
      simp only [map_zero, Fin.reduceFinMk]
      linear_combination -Polynomial.aeval (pdecVar 1) b * pdec_rel (k := k)

 
private noncomputable def pdecPsi : PdecCone k →ₐ[k] DualNumber (Polynomial k) :=
  pdecEval ![0, TrivSqZeroExt.inl Polynomial.X, DualNumber.eps] (by simp [sq])

private theorem pdecPsi_normal (α β : Polynomial k) (c : PdecCone k) :
    pdecPsi (Polynomial.aeval (pdecVar 1) α + Polynomial.aeval (pdecVar 1) β * pdecVar 2 +
      c * pdecVar 0) = TrivSqZeroExt.inl α + TrivSqZeroExt.inr β := by
  have h0 : pdecPsi (pdecVar 0 : PdecCone k) = 0 := pdecEval_var _ _ 0
  have h1 : pdecPsi (pdecVar 1 : PdecCone k) = TrivSqZeroExt.inl Polynomial.X :=
    pdecEval_var _ _ 1
  have h2 : pdecPsi (pdecVar 2 : PdecCone k) = DualNumber.eps := pdecEval_var _ _ 2
  have h : ∀ γ : Polynomial k, Polynomial.aeval (TrivSqZeroExt.inl Polynomial.X :
      DualNumber (Polynomial k)) γ = TrivSqZeroExt.inl γ := by
    intro γ
    have := Polynomial.aeval_algHom_apply
      (TrivSqZeroExt.inlAlgHom k (Polynomial k) (Polynomial k)) Polynomial.X γ
    simpa using this
  rw [map_add, map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, h0, h1, h2, h, h, mul_zero, add_zero]
  ext <;> simp

private theorem pdec_mem_x (f : PdecCone k) :
    f ∈ Ideal.span {(pdecVar 0 : PdecCone k)} ↔ pdecPsi f = 0 := by
  obtain ⟨α, β, c, rfl⟩ := pdec_normal f
  rw [pdecPsi_normal]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
    rw [← pdecPsi_normal α β c, ← hd, map_mul,
      show pdecPsi (pdecVar 0 : PdecCone k) = 0 from pdecEval_var _ _ 0, mul_zero]
  · intro h
    have h1 : α = 0 := by simpa using congrArg TrivSqZeroExt.fst h
    have h2 : β = 0 := by simpa using congrArg TrivSqZeroExt.snd h
    rw [h1, h2, map_zero, zero_mul, zero_add, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

 
noncomputable def pdecP (k : Type u) [Field k] : Ideal (PdecCone k) :=
  Ideal.span {pdecVar 0, pdecVar 2}

 
noncomputable def pdecM (k : Type u) [Field k] : Ideal (PdecCone k) :=
  Ideal.span {pdecVar 0, pdecVar 1, pdecVar 2}

private theorem pdec_mem_p (f : PdecCone k) : f ∈ pdecP k ↔ (pdecPsi f).fst = 0 := by
  constructor
  · intro h
    have : pdecP k ≤ RingHom.ker ((TrivSqZeroExt.fstHom (Polynomial k) (Polynomial k)
        (Polynomial k)).toRingHom.comp (pdecPsi (k := k)).toRingHom) := by
      rw [pdecP, Ideal.span_le]
      rintro _ (rfl | rfl)
      · change (pdecPsi (pdecVar 0 : PdecCone k)).fst = 0
        rw [show pdecPsi (pdecVar 0 : PdecCone k) = 0 from pdecEval_var _ _ 0]
        rfl
      · change (pdecPsi (pdecVar 2 : PdecCone k)).fst = 0
        rw [show pdecPsi (pdecVar 2 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 2]
        simp
    exact this h
  · obtain ⟨α, β, c, rfl⟩ := pdec_normal f
    rw [pdecPsi_normal]
    intro h
    have h1 : α = 0 := by simpa using h
    rw [h1, map_zero, zero_add]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

 
private noncomputable def pdecTheta : PdecCone k →ₐ[k] DualNumber k :=
  pdecEval ![DualNumber.eps, 0, 0] (by simp)

private theorem pdec_theta_m {f : PdecCone k} (h : f ∈ pdecM k) : (pdecTheta f).fst = 0 := by
  have : pdecM k ≤ RingHom.ker ((TrivSqZeroExt.fstHom k k k).toRingHom.comp
      (pdecTheta (k := k)).toRingHom) := by
    rw [pdecM, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · change (pdecTheta (pdecVar 0 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 0]
      simp
    · change (pdecTheta (pdecVar 1 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 1 : PdecCone k) = 0 from pdecEval_var _ _ 1]
      rfl
    · change (pdecTheta (pdecVar 2 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 2 : PdecCone k) = 0 from pdecEval_var _ _ 2]
      rfl
  exact this h

private theorem pdec_mem_m (f : PdecCone k) : f ∈ pdecM k ↔ (pdecTheta f).fst = 0 := by
  refine ⟨pdec_theta_m, fun h => ?_⟩
  obtain ⟨α, β, c, rfl⟩ := pdec_normal f
  have hx : (pdecVar 0 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  have hy : (pdecVar 1 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  have hz : (pdecVar 2 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hz))
    (Ideal.mul_mem_left _ _ hx)
  have hα : α = Polynomial.X * α.divX + Polynomial.C (α.coeff 0) :=
    (Polynomial.X_mul_divX_add α).symm
  have h1 : Polynomial.aeval (pdecVar 1 : PdecCone k) α =
      pdecVar 1 * Polynomial.aeval (pdecVar 1) α.divX + algebraMap k _ (α.coeff 0) := by
    conv_lhs => rw [hα]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have h2 := h
  rw [map_add, map_add, h1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add,
    pdec_theta_m (Ideal.mul_mem_left _ _ hz), pdec_theta_m (Ideal.mul_mem_left _ _ hx), map_add,
    TrivSqZeroExt.fst_add, pdec_theta_m (Ideal.mul_mem_right _ _ hy), AlgHom.commutes] at h2
  have h3 : α.coeff 0 = 0 := by simpa [TrivSqZeroExt.algebraMap_eq_inl] using h2
  rw [h1, h3, map_zero, add_zero]
  exact Ideal.mul_mem_right _ _ hy

private theorem pdec_theta_sq {f : PdecCone k} (h : f ∈ pdecM k ^ 2) : pdecTheta f = 0 := by
  have : pdecM k ^ 2 ≤ RingHom.ker (pdecTheta (k := k)).toRingHom := by
    rw [sq (pdecM k), Ideal.mul_le]
    intro a ha b hb
    have ha := pdec_theta_m ha
    have hb := pdec_theta_m hb
    change pdecTheta (a * b) = 0
    rw [map_mul]
    ext <;> simp [ha, hb]
  exact this h

private theorem pdec_p_sq :
    pdecP k ^ 2 = Ideal.span {(pdecVar 0 : PdecCone k)} ⊓ pdecM k ^ 2 := by
  have hx : (pdecVar 0 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hz : (pdecVar 2 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hsub : pdecP k ≤ pdecM k := by
    rw [pdecP, pdecM]
    exact Ideal.span_mono (by grind)
  have hxm : ∀ a ∈ pdecM k, a * pdecVar 0 ∈ pdecP k ^ 2 := by
    intro a ha
    rw [pdecM] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rw [sq (pdecP k)]
      rcases ha with rfl | rfl | rfl
      · exact Ideal.mul_mem_mul hx hx
      · have h1 : (pdecVar 1 * pdecVar 0 : PdecCone k) = pdecVar 2 * pdecVar 2 := by
          rw [mul_comm, pdec_rel, sq]
        exact h1 ▸ Ideal.mul_mem_mul hz hz
      · exact Ideal.mul_mem_mul hz hx
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Ideal.add_mem _ ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm (le_inf ?_ (Ideal.pow_right_mono hsub 2)) ?_
  · have hz2 : (pdecVar 2 * pdecVar 2 : PdecCone k) ∈ Ideal.span {(pdecVar 0 : PdecCone k)} := by
      rw [← sq, ← pdec_rel]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [sq (pdecP k), pdecP, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rcases hb with rfl | rfl
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · exact hz2
  · rintro f ⟨hf, hf'⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    refine hxm a ((pdec_mem_m a).mpr ?_)
    have h := pdec_theta_sq hf'
    rw [map_mul, show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from
      pdecEval_var _ _ 0] at h
    simpa using congrArg TrivSqZeroExt.snd h

 

@[book "prop:pdec-power-not-primary"]
theorem pdec_power_not_primary (k : Type u) [Field k] :
    ((pdecP k).IsPrime ∧ (pdecM k).IsMaximal) ∧ ¬ (pdecP k ^ 2).IsPrimary ∧
      pdecP k ^ 2 = Ideal.span {(pdecVar 0 : PdecCone k)} ⊓ pdecM k ^ 2 ∧
        PdecPrimaryTo (pdecP k) (Ideal.span {(pdecVar 0 : PdecCone k)}) ∧
          PdecPrimaryTo (pdecM k) (pdecM k ^ 2) := by
  have hp : (pdecP k).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have := (pdec_mem_p (1 : PdecCone k)).mp (h ▸ trivial)
      simp at this
    · rw [pdec_mem_p, map_mul, TrivSqZeroExt.fst_mul] at hab
      simpa only [pdec_mem_p] using mul_eq_zero.mp hab
  have hm : (pdecM k).IsMaximal := by
    have h : pdecM k = RingHom.ker ((TrivSqZeroExt.fstHom k k k).toRingHom.comp
        (pdecTheta (k := k)).toRingHom) := Ideal.ext pdec_mem_m
    rw [h]
    refine RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, ?_⟩
    change (pdecTheta (algebraMap k (PdecCone k) a)).fst = a
    rw [AlgHom.commutes]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  have hxP : (pdecVar 0 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hrad : (Ideal.span {(pdecVar 0 : PdecCone k)}).radical = pdecP k := by
    refine le_antisymm ?_ ?_
    · rw [hp.radical_le_iff, Ideal.span_singleton_le_iff_mem]
      exact hxP
    · rw [pdecP, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
      · refine ⟨2, ?_⟩
        rw [← pdec_rel]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨⟨hp, hm⟩, fun h => ?_, pdec_p_sq, ⟨Ideal.isPrimary_iff.mpr ⟨fun h => ?_, ?_⟩, hrad⟩,
    (pdec_maximal_radical hm).2 2 (by lia)⟩
  · have hz : (pdecVar 2 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
    have h1 : (pdecVar 0 * pdecVar 1 : PdecCone k) ∈ pdecP k ^ 2 :=
      pdec_rel (k := k) ▸ Ideal.pow_mem_pow hz 2
    rcases (Ideal.isPrimary_iff.mp h).2 h1 with h2 | h2
    · have h3 := pdec_theta_sq (pdec_p_sq (k := k) ▸ h2).2
      rw [show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 0] at h3
      simpa using congrArg TrivSqZeroExt.snd h3
    · rw [Ideal.radical_pow _ two_ne_zero, hp.radical, pdec_mem_p,
        show pdecPsi (pdecVar 1 : PdecCone k) = TrivSqZeroExt.inl Polynomial.X from
          pdecEval_var _ _ 1] at h2
      simp at h2
  · exact hp.ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxP))
  · intro a b hab
    rw [hrad, or_iff_not_imp_right]
    intro hb
    rw [pdec_mem_p] at hb
    rw [pdec_mem_x, map_mul] at hab
    rw [pdec_mem_x]
    have h1 : (pdecPsi a).fst = 0 := by
      simpa [hb] using congrArg TrivSqZeroExt.fst hab
    have h2 : (pdecPsi a).snd = 0 := by
      simpa [hb, h1] using congrArg TrivSqZeroExt.snd hab
    exact TrivSqZeroExt.ext h1 h2

end Cone

 

 

@[book "def:pdec-symbolic-power"]
def pdecSymbolicPower (p : Ideal A) [hp : p.IsPrime] (n : ℕ) : Ideal A where
  carrier := {a | ∃ s ∉ p, s * a ∈ p ^ n}
  zero_mem' := ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    rw [show s * t * (a + b) = t * (s * a) + s * (t * b) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  smul_mem' := by
    rintro c a ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

 

@[book "prop:pdec-symbolic"]
theorem pdec_symbolic (p : Ideal A) [hp : p.IsPrime] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {q : Ideal A | PdecPrimaryTo p q ∧ p ^ n ≤ q} (pdecSymbolicPower p n) ∧
      (pdecSymbolicPower p n = p ^ n ↔ (p ^ n).IsPrimary) := by
  have hle : p ^ n ≤ pdecSymbolicPower p n := fun a ha =>
    ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by rwa [one_mul]⟩
  have hsub : pdecSymbolicPower p n ≤ p := by
    rintro a ⟨s, hs, ha⟩
    exact (hp.mem_or_mem (Ideal.pow_le_self (by lia) ha)).resolve_left hs
  have hrad : (pdecSymbolicPower p n).radical = p := by
    refine le_antisymm (hp.radical_le_iff.mpr hsub) ?_
    calc p = (p ^ n).radical := by rw [Ideal.radical_pow p (by lia), hp.radical]
      _ ≤ _ := Ideal.radical_mono hle
  have hprim : PdecPrimaryTo p (pdecSymbolicPower p n) := by
    refine ⟨Ideal.isPrimary_iff.mpr
      ⟨fun h => hp.ne_top (top_le_iff.mp (h ▸ hsub)), fun {a b} hab => ?_⟩, hrad⟩
    rw [hrad, or_iff_not_imp_right]
    intro hb
    obtain ⟨s, hs, h⟩ := hab
    exact ⟨s * b, hp.mul_notMem hs hb, by rwa [show s * b * a = s * (a * b) by ring]⟩
  have hleast : ∀ q : Ideal A, PdecPrimaryTo p q → p ^ n ≤ q → pdecSymbolicPower p n ≤ q := by
    rintro q ⟨hq, hq'⟩ h a ⟨s, hs, ha⟩
    rw [mul_comm] at ha
    exact ((Ideal.isPrimary_iff.mp hq).2 (h ha)).resolve_right (hq' ▸ hs)
  refine ⟨⟨⟨hprim, hle⟩, fun q hq => hleast q hq.1 hq.2⟩, fun h => h ▸ hprim.1, fun h => ?_⟩
  refine le_antisymm (hleast _ ⟨h, ?_⟩ le_rfl) hle
  rw [Ideal.radical_pow p (by lia), hp.radical]

 

open Classical in
 

@[book "def:pdec-minimal-decomposition"]
abbrev PdecMinimalDecomposition (I : Ideal A) (t : Finset (Ideal A)) : Prop :=
  I.IsMinimalPrimaryDecomposition t

 
theorem pdec_minimal_iff (I : Ideal A) (t : Finset (Ideal A)) :
    PdecMinimalDecomposition I t ↔ ((I = ⨅ q ∈ t, q) ∧ ∀ q ∈ t, q.IsPrimary) ∧
      Set.InjOn Ideal.radical (t : Set (Ideal A)) ∧
        ∀ q ∈ t, ¬ (⨅ r ∈ t, ⨅ _ : r ≠ q, r) ≤ q := by
  classical
  have h1 : t.inf id = ⨅ q ∈ t, q := Finset.inf_eq_iInf t id
  have h2 : ∀ q, (t.erase q).inf id = ⨅ r ∈ t, ⨅ _ : r ≠ q, r := by
    intro q
    rw [Finset.inf_eq_iInf]
    simp only [Finset.mem_erase, iInf_and, id]
    refine iInf_congr fun r => ?_
    rw [iInf_comm]
  constructor
  · intro h
    refine ⟨⟨by rw [← h1, h.inf_eq], fun q hq => h.primary hq⟩, ?_, fun q hq => ?_⟩
    · have := h.injOn
      simpa only [Submodule.colon_univ] using this
    · rw [← h2]
      convert h.minimal hq
  · rintro ⟨⟨h3, h4⟩, h5, h6⟩
    refine ⟨by rw [h1, h3], fun q hq => h4 q hq, ?_, fun q hq => ?_⟩
    · refine Set.injOn_iff_pairwise_ne.mp ?_
      simpa only [Submodule.colon_univ] using h5
    · have := h6 q hq
      rw [← h2] at this
      convert this

 

@[book "prop:pdec-minimal-exists"]
theorem pdec_minimal_exists [IsNoetherianRing A] (I : Ideal A) :
    ∃ t : Finset (Ideal A), PdecMinimalDecomposition I t := by
  obtain ⟨t, ht⟩ := (Submodule.isLasker A A).exists_isMinimalPrimaryDecomposition I
  exact ⟨t, by convert ht⟩

private theorem pdec_image_radical {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    Ideal.radical '' (t : Set (Ideal A)) =
      {p | p.IsPrime ∧ ∃ x : A, p = (I.colon {x}).radical} := by
  have h := ht.image_radical_eq_associated_primes
  simp only [Submodule.colon_univ] at h
  rw [show (Ideal.radical '' (t : Set (Ideal A))) = I.associatedPrimes from h]
  ext p
  exact Submodule.isAssociatedPrime_def

 

@[book "thm:pdec-first-uniqueness"]
theorem pdec_first_uniqueness {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    Ideal.radical '' (t : Set (Ideal A)) =
        {p | p.IsPrime ∧ ∃ x : A, p = (I.colon {x}).radical} ∧
      ∀ t' : Finset (Ideal A), PdecMinimalDecomposition I t' →
        Ideal.radical '' (t' : Set (Ideal A)) = Ideal.radical '' (t : Set (Ideal A)) ∧
          t'.card = t.card := by
  classical
  refine ⟨pdec_image_radical ht, fun t' ht' => ?_⟩
  have h : Ideal.radical '' (t' : Set (Ideal A)) = Ideal.radical '' (t : Set (Ideal A)) := by
    rw [pdec_image_radical ht, pdec_image_radical ht']
  refine ⟨h, ?_⟩
  rw [← Finset.card_image_of_injOn ((pdec_minimal_iff I t).mp ht).2.1,
    ← Finset.card_image_of_injOn ((pdec_minimal_iff I t').mp ht').2.1]
  congr 1
  exact Finset.coe_injective (by simpa using h)

 

section Associated

variable (A) (M : Type v) [AddCommGroup M] [Module A M]

 

@[book "def:pdec-associated-prime"]
def pdecAss : Set (Ideal A) := {p | p.IsPrime ∧ ∃ x : M, ∀ a, a ∈ p ↔ a • x = 0}

 
theorem pdec_ass_eq [IsNoetherianRing A] : pdecAss A M = associatedPrimes A M := by
  ext p
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  simp only [pdecAss, Set.mem_ofPred_eq, SetLike.ext_iff, mem_colon_singleton, mem_bot]

variable {A M}

 

@[book "prop:pdec-ass-nonempty"]
theorem pdec_ass_nonempty [IsNoetherianRing A] :
    (∀ p : Ideal A, Maximal (fun I : Ideal A => ∃ x : M, x ≠ 0 ∧ ∀ a, a ∈ I ↔ a • x = 0) p →
      p.IsPrime) ∧ (Nontrivial M → (pdecAss A M).Nonempty) ∧
        ∀ x : M, x ≠ 0 → ∃ p ∈ pdecAss A M, ∀ a : A, a • x = 0 → a ∈ p := by
  refine ⟨?_, fun _ => pdec_ass_eq A M ▸ associatedPrimes.nonempty A M, fun x hx => ?_⟩
  · rintro p ⟨⟨x, hx, hp⟩, hmax⟩
    refine Ideal.isPrime_iff.mpr ⟨fun h => hx ?_, fun {a b} hab => ?_⟩
    · simpa using (hp 1).mp (h ▸ trivial)
    · rw [or_iff_not_imp_right]
      intro hb
      rw [hp] at hb hab
      let J : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M (b • x))
      have hJ : ∀ c, c ∈ J ↔ c • b • x = 0 := fun c => Iff.rfl
      have hle : p ≤ J := fun c hc => by
        rw [hJ, smul_comm, (hp c).mp hc, smul_zero]
      exact hmax ⟨b • x, hb, hJ⟩ hle ((hJ a).mpr (by rwa [mul_smul] at hab))
  · obtain ⟨p, hp, h⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A x hx
    exact ⟨p, pdec_ass_eq A M ▸ hp, fun a ha => h (mem_colon_singleton.mpr ha)⟩

 

@[book "thm:pdec-zero-divisors"]
theorem pdec_zero_divisors [IsNoetherianRing A] :
    {a : A | ∃ x : M, x ≠ 0 ∧ a • x = 0} = ⋃ p ∈ pdecAss A M, (p : Set A) := by
  rw [pdec_ass_eq, biUnion_associatedPrimes_eq_zero_divisors]

 
theorem pdec_ass_quotient (p : Ideal A) (hp : p.IsPrime) : pdecAss A (A ⧸ p) = {p} := by
  have key : ∀ x : A ⧸ p, x ≠ 0 → ∀ a : A, a • x = 0 ↔ a ∈ p := by
    intro x hx a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => (hp.mem_or_mem h).resolve_right hx, fun h => p.mul_mem_right _ h⟩
  ext q
  constructor
  · rintro ⟨hq, x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr ((hx 1).mpr (smul_zero _)))
    exact Ideal.ext fun a => (hx a).trans (key x hx0 a)
  · rintro rfl
    refine ⟨hp, 1, fun a => (key 1 ?_ a).symm⟩
    have := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    exact one_ne_zero

 

@[book "prop:pdec-ass-exact"]
theorem pdec_ass_exact :
    ((∀ {M' : Type v} {M'' : Type w} [AddCommGroup M'] [Module A M'] [AddCommGroup M'']
        [Module A M''] (f : M' →ₗ[A] M) (g : M →ₗ[A] M''), Function.Injective f →
          Function.Exact f g →
            pdecAss A M' ⊆ pdecAss A M ∧ pdecAss A M ⊆ pdecAss A M' ∪ pdecAss A M'') ∧
      ∀ p : Ideal A, p.IsPrime → pdecAss A (A ⧸ p) = {p}) ∧
      (IsNoetherianRing A → ∀ S : Submonoid A,
        pdecAss (Localization S) (LocalizedModule S M) =
          Ideal.map (algebraMap A (Localization S)) ''
            {p | p ∈ pdecAss A M ∧ Disjoint (S : Set A) p}) := by
  refine ⟨⟨?_, pdec_ass_quotient⟩, ?_⟩
  · intro M' M'' _ _ _ _ f g hf hfg
    constructor
    · rintro p ⟨hp, x, hx⟩
      refine ⟨hp, f x, fun a => ?_⟩
      rw [hx, ← map_smul, map_eq_zero_iff f hf]
    · rintro p ⟨hp, x, hx⟩
      by_cases h : ∃ a ∉ p, ∃ y, f y = a • x
      · obtain ⟨a, ha, y, hy⟩ := h
        refine Or.inl ⟨hp, y, fun b => ?_⟩
        rw [← map_eq_zero_iff f hf, map_smul, hy, ← mul_smul, ← hx]
        exact ⟨fun hb => p.mul_mem_right _ hb, fun hb => (hp.mem_or_mem hb).resolve_right ha⟩
      · refine Or.inr ⟨hp, g x, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · rw [← map_smul, (hx a).mp ha, map_zero]
        · by_contra hap
          rw [← map_smul] at ha
          exact h ⟨a, hap, (hfg _).mp ha⟩
  · intro _ S
    have : IsNoetherianRing (Localization S) := IsLocalization.isNoetherianRing S _ inferInstance
    have key :=
    Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
        S (Localization S) (LocalizedModule.mkLinearMap S M)
    rw [pdec_ass_eq, pdec_ass_eq, ← key]
    ext q
    constructor
    · intro hq
      have hq' : q.IsPrime := by
        refine (IsLocalization.isPrime_iff_isPrime_disjoint S _ _).mpr ⟨hq.1, ?_⟩
        refine (IsLocalization.disjoint_under_iff S _ q).mpr fun h => hq.1.ne_top ?_
        rw [h, Ideal.comap_top]
      exact ⟨q.comap (algebraMap A (Localization S)),
        ⟨hq, ((IsLocalization.isPrime_iff_isPrime_disjoint S _ _).mp hq').2⟩,
        IsLocalization.map_under S _ q⟩
    · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
      have h : (p.map (algebraMap A (Localization S))).comap (algebraMap A (Localization S)) = p :=
        IsLocalization.under_map_of_isPrime_disjoint S (Localization S) hp.1 hpS
      rw [Set.mem_preimage, h]
      exact hp

 

structure PdecPrimeChain (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A) :
    Prop where
   
  isPrime : ∀ i, (p i).IsPrime
   
  bot : N 0 = ⊥
   
  top : N (Fin.last n) = ⊤
   
  lt : ∀ i : Fin n, N i.castSucc < N i.succ
   
  quot : ∀ i : Fin n,
    Nonempty ((↥(N i.succ) ⧸ (N i.castSucc).submoduleOf (N i.succ)) ≃ₗ[A] A ⧸ p i)

private theorem pdec_ass_equiv {N : Type w} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    pdecAss A M ⊆ pdecAss A N := by
  rintro p ⟨hp, x, hx⟩
  refine ⟨hp, e x, fun a => ?_⟩
  rw [hx, ← map_smul, map_eq_zero_iff e e.injective]

 

@[book "prop:pdec-ass-finite"]
theorem pdec_ass_finite [IsNoetherianRing A] [Module.Finite A M] :
    (∃ (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A), PdecPrimeChain n N p) ∧
      (∀ (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A),
        PdecPrimeChain n N p → pdecAss A M ⊆ Set.range p) ∧ (pdecAss A M).Finite := by
  refine ⟨?_, ?_, pdec_ass_eq A M ▸ associatedPrimes.finite A M⟩
  · obtain ⟨s, h0, h1⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A M
    have hs := s.step
    choose hle p e using fun i => (hs i : (s i.castSucc).IsQuotientEquivQuotientPrime (s i.succ))
    refine ⟨s.length, s, fun i => (p i).asIdeal, fun i => (p i).isPrime, h0, h1, fun i => ?_, e⟩
    refine lt_of_le_of_ne (hle i) fun h => ?_
    obtain ⟨e⟩ := e i
    have h1 : Nontrivial (A ⧸ (p i).asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr (p i).isPrime.ne_top
    have h2 : (s i.castSucc).submoduleOf (s i.succ) = ⊤ := by
      rw [submoduleOf, ← h, comap_subtype_self]
    have h3 := e.toEquiv.nontrivial
    exact Submodule.Quotient.nontrivial_iff.mp h3 h2
  · intro n N p h
    have key : ∀ (i : ℕ) (hi : i < n + 1), pdecAss A (N ⟨i, hi⟩) ⊆ Set.range p := by
      intro i
      induction i with
      | zero =>
        rintro hi q ⟨hq, x, hx⟩
        have hx0 : x = 0 := by
          have this : (x : M) ∈ N 0 := x.2
          rw [h.bot, mem_bot] at this
          exact Subtype.ext this
        exact absurd ((Ideal.eq_top_iff_one q).mpr ((hx 1).mpr (by rw [hx0, smul_zero])))
          hq.ne_top
      | succ i ih =>
        intro hi
        let j : Fin n := ⟨i, by lia⟩
        obtain ⟨e⟩ := h.quot j
        have hle : N j.castSucc ≤ N j.succ := (h.lt j).le
        have h1 := ((pdec_ass_exact (A := A) (M := ↥(N j.succ))).1.1
          ((N j.castSucc).submoduleOf (N j.succ)).subtype
          ((N j.castSucc).submoduleOf (N j.succ)).mkQ (injective_subtype _)
          (LinearMap.exact_subtype_mkQ _)).2
        refine h1.trans (Set.union_subset ?_ ?_)
        · exact (pdec_ass_equiv (submoduleOfEquivOfLe hle)).trans (ih _)
        · refine (pdec_ass_equiv e).trans ?_
          rw [pdec_ass_quotient _ (h.isPrime j), Set.singleton_subset_iff]
          exact ⟨j, rfl⟩
    have h1 := key n (Nat.lt_succ_self n)
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, h.top] at h1
    exact (pdec_ass_equiv topEquiv.symm).trans h1

 

@[book "thm:pdec-ass-supp"]
theorem pdec_ass_supp [IsNoetherianRing A] [Module.Finite A M] :
    (pdecAss A M ⊆ PrimeSpectrum.asIdeal '' Module.support A M) ∧
      {p | Minimal (· ∈ pdecAss A M) p} = (Module.annihilator A M).minimalPrimes ∧
        {p | Minimal (· ∈ PrimeSpectrum.asIdeal '' Module.support A M) p} =
          (Module.annihilator A M).minimalPrimes := by
  have hsupp : PrimeSpectrum.asIdeal '' Module.support A M =
      {p | p.IsPrime ∧ Module.annihilator A M ≤ p} := by
    rw [Module.support_eq_zeroLocus]
    ext p
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.isPrime, hq⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
  have hsub : pdecAss A M ⊆ {p | p.IsPrime ∧ Module.annihilator A M ≤ p} := by
    rintro p ⟨hp, x, hx⟩
    exact ⟨hp, fun a ha => (hx a).mpr (Module.mem_annihilator.mp ha x)⟩
  have hmin : (Module.annihilator A M).minimalPrimes ⊆ pdecAss A M :=
    pdec_ass_eq A M ▸ Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A M
  refine ⟨hsupp ▸ hsub, ?_, by rw [hsupp]; rfl⟩
  ext p
  constructor
  · rintro ⟨hp, hp'⟩
    have := (hsub hp).1
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (hsub hp).2
    exact (le_antisymm hqp (hp' (hmin hq) hqp)) ▸ hq
  · exact fun hp => ⟨hmin hp, fun q hq hqp => hp.2 (hsub hq) hqp⟩

end Associated

 
private theorem pdec_ass_mod {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherianRing A]
    (N : Submodule A M) : N.associatedPrimes = pdecAss A (M ⧸ N) := by
  ext p
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨N.mkQ x, fun a => ?_⟩
    rw [mem_colon_singleton, ← map_smul, mkQ_apply, Quotient.mk_eq_zero]
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    refine ⟨x, Ideal.ext fun a => ?_⟩
    rw [hx, mem_colon_singleton, ← map_smul, mkQ_apply, Quotient.mk_eq_zero]

 

@[book "prop:pdec-ass-decomposition"]
theorem pdec_ass_decomposition [IsNoetherianRing A] {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    pdecAss A (A ⧸ I) = Ideal.radical '' (t : Set (Ideal A)) := by
  rw [← pdec_ass_mod I, pdec_image_radical ht]
  ext p
  exact Submodule.isAssociatedPrime_def

 

 

@[book "def:pdec-embedded-prime"]
def PdecIsolated (t : Finset (Ideal A)) (p : Ideal A) : Prop :=
  p ∈ Ideal.radical '' (t : Set (Ideal A)) ∧
    ∀ p' ∈ Ideal.radical '' (t : Set (Ideal A)), p' ≤ p → p' = p

 

@[book "def:pdec-embedded-prime"]
def PdecEmbedded (t : Finset (Ideal A)) (p : Ideal A) : Prop :=
  p ∈ Ideal.radical '' (t : Set (Ideal A)) ∧
    ∃ p' ∈ Ideal.radical '' (t : Set (Ideal A)), p' < p

 
@[book "def:pdec-isolated-component"]
def PdecIsolatedComponent (t : Finset (Ideal A)) (q : Ideal A) : Prop :=
  q ∈ t ∧ PdecIsolated t q.radical

 
theorem pdec_embedded_iff (t : Finset (Ideal A)) {p : Ideal A}
    (hp : p ∈ Ideal.radical '' (t : Set (Ideal A))) : PdecEmbedded t p ↔ ¬ PdecIsolated t p := by
  constructor
  · rintro ⟨-, p', hp', hlt⟩ ⟨-, h⟩
    exact hlt.ne (h p' hp' hlt.le)
  · intro h
    simp only [PdecIsolated, not_and, not_forall] at h
    obtain ⟨p', hp', hle, hne⟩ := h hp
    exact ⟨hp, p', hp', lt_of_le_of_ne hle hne⟩

private theorem pdec_isolated_eq {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) : {p | PdecIsolated t p} = I.minimalPrimes := by
  obtain ⟨⟨hI, hprim⟩, -, -⟩ := (pdec_minimal_iff I t).mp ht
  have hle : ∀ p ∈ Ideal.radical '' (t : Set (Ideal A)), p.IsPrime ∧ I ≤ p := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨Ideal.isPrime_radical (hprim q hq), hI ▸ (iInf₂_le q hq).trans Ideal.le_radical⟩
  have hmin := Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht
  ext p
  constructor
  · rintro ⟨hp, h⟩
    have := (hle p hp).1
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (hle p hp).2
    exact h q (hmin hq) hqp ▸ hq
  · exact fun hp => ⟨hmin hp, fun p' hp' h => le_antisymm h (hp.2 (hle p' hp') h)⟩

 

@[book "prop:pdec-isolated-minimal"]
theorem pdec_isolated_minimal {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    {p | PdecIsolated t p} = I.minimalPrimes ∧ I.radical = sInf {p | PdecIsolated t p} ∧
      {Z | Maximal (fun s : Set (PrimeSpectrum A) =>
        IsIrreducible s ∧ s ⊆ zeroLocus (I : Set A)) Z} =
        (fun p : Ideal A => zeroLocus (p : Set A)) '' {p | PdecIsolated t p} := by
  have h := pdec_isolated_eq ht
  exact ⟨h, by rw [h, Ideal.sInf_minimalPrimes], by rw [h]; exact (prsp_minimal_components I).2.2⟩

private theorem pdec_isolated_formula {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) {q : Ideal A} (hq : PdecIsolatedComponent t q) (a : A) :
    a ∈ q ↔ ∃ s ∉ q.radical, s * a ∈ I := by
  classical
  obtain ⟨⟨hI, hprim⟩, hinj, -⟩ := (pdec_minimal_iff I t).mp ht
  obtain ⟨hqt, -, hiso⟩ := hq
  have hqp := Ideal.isPrime_radical (hprim q hqt)
  constructor
  · intro ha
    have h1 : ¬ (t.erase q).inf id ≤ q.radical := by
      intro h
      obtain ⟨r, hr, hrq⟩ := (Ideal.IsPrime.inf_le' hqp).mp h
      rw [Finset.mem_erase] at hr
      have h2 := hiso r.radical ⟨r, hr.2, rfl⟩ (hqp.radical_le_iff.mpr hrq)
      exact hr.1 (hinj hr.2 hqt h2)
    obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp h1
    refine ⟨s, hs', ?_⟩
    rw [hI]
    simp only [mem_iInf]
    intro r hr
    by_cases hrq : r = q
    · exact hrq ▸ Ideal.mul_mem_left _ _ ha
    · exact Ideal.mul_mem_right _ _
        ((Finset.inf_le (Finset.mem_erase.mpr ⟨hrq, hr⟩) : (t.erase q).inf id ≤ r) hs)
  · rintro ⟨s, hs, h⟩
    have h1 : I ≤ q := hI ▸ iInf₂_le q hqt
    rw [mul_comm] at h
    exact ((Ideal.isPrimary_iff.mp (hprim q hqt)).2 (h1 h)).resolve_right hs

 

@[book "thm:pdec-second-uniqueness"]
theorem pdec_second_uniqueness {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) {q : Ideal A} (hq : PdecIsolatedComponent t q) :
    ((∀ [q.radical.IsPrime], q = (I.map (algebraMap A (Localization.AtPrime q.radical))).comap
        (algebraMap A (Localization.AtPrime q.radical))) ∧
      ∀ a, a ∈ q ↔ ∃ s ∉ q.radical, s * a ∈ I) ∧
      ∀ t' : Finset (Ideal A), PdecMinimalDecomposition I t' → PdecIsolatedComponent t' q := by
  have hform := pdec_isolated_formula ht hq
  refine ⟨⟨fun {_} => Ideal.ext fun a => ?_, hform⟩, fun t' ht' => ?_⟩
  · rw [hform, Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff q.radical.primeCompl]
    rfl
  · have h1 : PdecIsolated t' q.radical := by
      have := (pdec_isolated_eq ht).trans (pdec_isolated_eq ht').symm
      exact (Set.ext_iff.mp this _).mp hq.2
    obtain ⟨q', hq't, hq'⟩ := h1.1
    have h2 : PdecIsolatedComponent t' q' := ⟨hq't, hq'.symm ▸ h1⟩
    have h3 : q' = q := by
      ext a
      rw [hform, pdec_isolated_formula ht' h2, hq']
    exact h3 ▸ h2

 

section Modules

variable {M : Type v} [AddCommGroup M] [Module A M]

 

@[book "def:pdec-primary-submodule"]
abbrev PdecPrimarySubmodule (N : Submodule A M) : Prop := N.IsPrimary

open Pointwise in
 

theorem pdec_primary_submodule_iff (N : Submodule A M) :
    PdecPrimarySubmodule N ↔ N ≠ ⊤ ∧
      ∀ (a : A) (x : M), a • x ∈ N → x ∉ N → ∃ n, 1 ≤ n ∧ ∀ y : M, a ^ n • y ∈ N := by
  have h : ∀ (a : A) (n : ℕ), (a ^ n • (⊤ : Submodule A M) ≤ N) ↔ ∀ y : M, a ^ n • y ∈ N :=
    fun a n => ⟨fun h y => h (smul_mem_pointwise_smul y _ ⊤ trivial), by
      rintro h _ ⟨y, -, rfl⟩
      exact h y⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a x hax hx => ?_⟩
    obtain ⟨n, hn⟩ := (h2 hax).resolve_left hx
    refine ⟨n + 1, by lia, fun y => ?_⟩
    rw [pow_succ', mul_smul]
    exact N.smul_mem a ((h a n).mp hn y)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun {a x} hax => ?_⟩
    by_cases hx : x ∈ N
    · exact Or.inl hx
    · obtain ⟨n, -, hn⟩ := h2 a x hax hx
      exact Or.inr ⟨n, (h a n).mpr hn⟩

 

@[book "def:pdec-irreducible"]
def PdecIrreducible (N : Submodule A M) : Prop :=
  N ≠ ⊤ ∧ ∀ N₁ N₂ : Submodule A M, N = N₁ ⊓ N₂ → N = N₁ ∨ N = N₂

 

theorem pdec_irreducible_iff (N : Submodule A M) : PdecIrreducible N ↔ InfIrred N := by
  rw [PdecIrreducible, InfIrred, isMax_iff_eq_top]
  refine and_congr Iff.rfl ⟨fun h N₁ N₂ h' => ?_, fun h N₁ N₂ h' => ?_⟩
  · exact (h N₁ N₂ h'.symm).imp Eq.symm Eq.symm
  · exact (h h'.symm).imp Eq.symm Eq.symm

 

@[book "prop:pdec-irreducible-primary"]
theorem pdec_irreducible_primary [IsNoetherian A M] :
    (∀ N : Submodule A M, ∃ s : Finset (Submodule A M),
      (N = ⨅ L ∈ s, L) ∧ ∀ L ∈ s, PdecIrreducible L) ∧
      ∀ N : Submodule A M, PdecIrreducible N → PdecPrimarySubmodule N := by
  refine ⟨fun N => ?_, fun N hN => ((pdec_irreducible_iff N).mp hN).isPrimary⟩
  obtain ⟨s, hs, h⟩ := exists_infIrred_decomposition N
  exact ⟨s, by rw [← hs, Finset.inf_eq_iInf]; rfl, fun L hL => (pdec_irreducible_iff L).mpr (h hL)⟩

open Classical in
 

@[book "cor:pdec-modules"]
theorem pdec_modules [IsNoetherianRing A] [Module.Finite A M] (N : Submodule A M) :
    (∃ t : Finset (Submodule A M), N.IsMinimalPrimaryDecomposition t) ∧
      ∀ t : Finset (Submodule A M), N.IsMinimalPrimaryDecomposition t →
        (fun L : Submodule A M => (L.colon Set.univ).radical) '' t = pdecAss A (M ⧸ N) := by
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := (Submodule.isLasker A M).exists_isMinimalPrimaryDecomposition N
    exact ⟨t, by convert ht⟩
  · rw [ht.image_radical_eq_associated_primes, pdec_ass_mod]

end Modules

 

section Monomial

open MvPolynomial

variable {σ : Type v} {k : Type u} [Field k]

 
def PdecMonomialIdeal (I : Ideal (MvPolynomial σ k)) : Prop :=
  ∃ S : Set (σ →₀ ℕ), I = Ideal.span ((fun s => monomial s (1 : k)) '' S)

 

@[book "prop:pdec-monomial"]
theorem pdec_monomial {I : Ideal (MvPolynomial σ k)} (hI : PdecMonomialIdeal I) (u v : σ →₀ ℕ)
    (huv : ∀ i, u i = 0 ∨ v i = 0) :
    I ⊔ Ideal.span {monomial u 1 * monomial v 1} =
      (I ⊔ Ideal.span {monomial u 1}) ⊓ (I ⊔ Ideal.span {monomial v 1}) := by
  obtain ⟨S, rfl⟩ := hI
  have h : ∀ (w : σ →₀ ℕ) (f : MvPolynomial σ k),
      f ∈ Ideal.span ((fun s => monomial s (1 : k)) '' S) ⊔ Ideal.span {monomial w 1} ↔
        ∀ m ∈ f.support, (∃ s ∈ S, s ≤ m) ∨ w ≤ m := by
    intro w f
    rw [← Set.image_singleton (f := fun s => monomial s (1 : k)), ← Ideal.span_union,
      ← Set.image_union, mem_ideal_span_monomial_image]
    refine forall₂_congr fun m _ => ?_
    simp [or_and_right, exists_or, or_comm]
  ext f
  rw [monomial_mul_monomial, one_mul, Submodule.mem_inf, h, h, h, ← forall₂_and]
  refine forall₂_congr fun m _ => ?_
  rw [← or_and_left]
  refine or_congr Iff.rfl ⟨fun hm => ?_, fun hm i => ?_⟩
  · exact ⟨le_self_add.trans hm, le_add_self.trans hm⟩
  · have h1 := hm.1 i
    have h2 := hm.2 i
    rw [Finsupp.add_apply]
    rcases huv i with h | h <;> lia

 
noncomputable def pdecPowers (k : Type u) [Field k] (s : Set σ) (a : σ → ℕ) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun i => (X i : MvPolynomial σ k) ^ a i) '' s)

private theorem pdec_mem_powers (s : Set σ) (a : σ → ℕ) (f : MvPolynomial σ k) :
    f ∈ pdecPowers k s a ↔ ∀ m ∈ f.support, ∃ i ∈ s, a i ≤ m i := by
  classical
  have h : (fun i => (X i : MvPolynomial σ k) ^ a i) '' s =
      (fun m => monomial m (1 : k)) '' ((fun i => Finsupp.single i (a i)) '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => by rw [X_pow_eq_monomial]
  rw [pdecPowers, h, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ => ?_
  simp

 

private theorem pdec_reduce (s : Set σ) (a : σ → ℕ) (f : MvPolynomial σ k) :
    ∃ g, f - g ∈ pdecPowers k s a ∧ ∀ m ∈ g.support, ∀ i ∈ s, m i < a i := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases h : ∃ i ∈ s, a i ≤ m i
    · refine ⟨0, ?_, by simp⟩
      rw [sub_zero, pdec_mem_powers]
      intro m' hm'
      rwa [Finset.mem_singleton.mp (support_monomial_subset hm')]
    · refine ⟨monomial m c, by simp, fun m' hm' i hi => ?_⟩
      rw [Finset.mem_singleton.mp (support_monomial_subset hm')]
      push Not at h
      exact h i hi
  | add f f' hf hf' =>
    obtain ⟨g, hg, h⟩ := hf
    obtain ⟨g', hg', h'⟩ := hf'
    refine ⟨g + g', ?_, fun m hm => ?_⟩
    · rw [add_sub_add_comm]
      exact Ideal.add_mem _ hg hg'
    · exact (Finset.mem_union.mp (support_add hm)).elim (h m) (h' m)

 

@[book "lem:pdec-monomial-pieces"]
theorem pdec_monomial_pieces (s : Set σ) (a : σ → ℕ) (ha : ∀ i ∈ s, 1 ≤ a i) :
    PdecPrimaryTo (Ideal.span ((X : σ → MvPolynomial σ k) '' s)) (pdecPowers k s a) ∧
      ∀ (t : ℕ) (J : Fin t → Ideal (MvPolynomial σ k)), (∀ l, PdecMonomialIdeal (J l)) →
        (∀ l, ¬ J l ≤ pdecPowers k s a) → ¬ (⨅ l, J l) ≤ pdecPowers k s a := by
  classical
  have hP : Ideal.span ((X : σ → MvPolynomial σ k) '' s) = pdecPowers k s fun _ => 1 := by
    simp [pdecPowers]
  have hp : (Ideal.span ((X : σ → MvPolynomial σ k) '' s)).IsPrime := span_X_image_isPrime s
  have hrad : (pdecPowers k s a).radical = Ideal.span ((X : σ → MvPolynomial σ k) '' s) := by
    refine le_antisymm (hp.radical_le_iff.mpr ?_) ?_
    · rw [pdecPowers, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : (X i : MvPolynomial σ k) ∈ Ideal.span ((X : σ → MvPolynomial σ k) '' s) :=
        Ideal.subset_span ⟨i, hi, rfl⟩
      exact Ideal.pow_mem_of_mem _ hi' _ (ha i hi)
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨a i, Ideal.subset_span ⟨i, hi, rfl⟩⟩
  refine ⟨⟨Ideal.isPrimary_iff.mpr ⟨fun h => ?_, fun {f g} hfg => ?_⟩, hrad⟩, ?_⟩
  · rw [h, Ideal.radical_top] at hrad
    exact hp.ne_top hrad.symm
  · rw [hrad]
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    obtain ⟨f', hff', hf'⟩ := pdec_reduce s a f
    obtain ⟨g', hgg', hg'⟩ := pdec_reduce s (fun _ => 1) g
    have hf0 : f' ≠ 0 := by
      rintro rfl
      exact hf (by simpa using hff')
    have hg0 : g' ≠ 0 := by
      rintro rfl
      exact hg (hP ▸ by simpa using hgg')
    have h1 : f' * g ∈ pdecPowers k s a := by
      have := Ideal.sub_mem _ hfg (Ideal.mul_mem_right g _ hff')
      rwa [show f * g - (f - f') * g = f' * g by ring] at this
    obtain ⟨N, hN⟩ : g - g' ∈ (pdecPowers k s a).radical := by rwa [hrad, hP]
    have h2 : f' * g' ^ N ∈ pdecPowers k s a := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow g' (g' - g) N
      rw [sub_sub_cancel] at hc
      have h3 : (g' - g) ^ N ∈ pdecPowers k s a := by
        rw [← neg_sub g g', neg_pow]
        exact Ideal.mul_mem_left _ _ hN
      rw [show f' * g' ^ N = f' * g * c + f' * (g' - g) ^ N by linear_combination f' * hc]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h3)
    have h4 : ∀ n, ∀ m ∈ (g' ^ n).support, ∀ i ∈ s, m i = 0 := by
      intro n
      induction n with
      | zero =>
        intro m hm i _
        have := (mem_support_iff.mp hm)
        rw [pow_zero, coeff_one, ne_eq, ite_eq_right_iff, not_forall] at this
        obtain ⟨h, -⟩ := this
        rw [← h, Finsupp.zero_apply]
      | succ n ih =>
        intro m hm i hi
        rw [pow_succ] at hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
        rw [Finsupp.add_apply, ih m₁ hm₁ i hi, Nat.lt_one_iff.mp (hg' m₂ hm₂ i hi)]
    have h5 : f' * g' ^ N ≠ 0 := mul_ne_zero hf0 (pow_ne_zero N hg0)
    obtain ⟨m, hm⟩ := support_nonempty.mpr h5
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    obtain ⟨i, hi, h6⟩ := (pdec_mem_powers s a _).mp h2 _ hm
    rw [Finsupp.add_apply, h4 N m₂ hm₂ i hi, add_zero] at h6
    exact absurd h6 (not_le.mpr (hf' m₁ hm₁ i hi))
  · intro t J hJ hJq hle
    have h1 : ∀ l, ∃ m : σ →₀ ℕ, monomial m (1 : k) ∈ J l ∧ ∀ i ∈ s, m i < a i := by
      intro l
      obtain ⟨S, hS⟩ := hJ l
      by_contra hcon
      push Not at hcon
      refine hJq l ?_
      rw [hS, Ideal.span_le]
      rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, pdec_mem_powers]
      intro m' hm'
      rw [Finset.mem_singleton.mp (support_monomial_subset hm')]
      exact hcon m (hS ▸ Ideal.subset_span ⟨m, hm, rfl⟩)
    choose m hm hm' using h1
    let u : σ →₀ ℕ := Finset.univ.sup m
    have hu : monomial u (1 : k) ∈ ⨅ l, J l := by
      rw [mem_iInf]
      intro l
      have hle : m l ≤ u := Finset.le_sup (f := m) (Finset.mem_univ l)
      rw [show monomial u (1 : k) = monomial (u - m l) 1 * monomial (m l) 1 by
        rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]]
      exact Ideal.mul_mem_left _ _ (hm l)
    obtain ⟨i, hi, h⟩ := (pdec_mem_powers s a _).mp (hle hu) u (by simp [mem_support_iff])
    have h2 : u i < a i := by
      have h3 : ∀ T : Finset (Fin t), (T.sup m) i < a i := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ha i hi
        | insert l T _ ih =>
          rw [Finset.sup_insert, Finsupp.sup_apply]
          exact max_lt (hm' l i hi) ih
      exact h3 _
    exact absurd h (not_le.mpr h2)

end Monomial

end Math3.A7
```
-/

/-!
## A7 Chapter 5: Integral Extensions

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch05IntegralExtensions.lean) · 30 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 5 of A7 Commutative Algebra. An extension of rings `A ⊆ B` is an
`A`-algebra `B` with an injective map `A → B` (`FaithfulSMul A B`). Where the injectivity is not
needed it is left out. For an ideal `q` of `B` the ideal `q ∩ A` is `q.under A`. An element is
integral if Mathlib's `IsIntegral` holds, and the integral closure is `integralClosure A B`.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

open Polynomial

universe u v w

 

 

@[book "def:intx-integral"]
abbrev IntxIntegral (A : Type u) {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (b : B) :
    Prop :=
  IsIntegral A b

 

@[book "def:intx-integral-extension"]
abbrev IntxIntegralExtension (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Prop :=
  Algebra.IsIntegral A B

 

@[book "def:intx-finite-algebra"]
abbrev IntxFiniteAlgebra (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Prop :=
  Module.Finite A B

 

@[book "lem:intx-determinant-trick"]
theorem intx_determinant_trick {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (m : Fin n → M) (hm : Submodule.span A (Set.range m) = ⊤) (I : Ideal A)
    (θ : Module.End A M) (hθ : LinearMap.range θ ≤ I • ⊤) :
    ∃ a : ℕ → A, (∀ i, a i ∈ I) ∧ θ ^ n + ∑ i ∈ Finset.range n, a i • θ ^ i = 0 := by
  classical
  cases subsingleton_or_nontrivial A
  · have : Subsingleton M := Module.subsingleton A M
    exact ⟨fun _ => 0, fun _ => I.zero_mem, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  obtain ⟨N, hN, h⟩ := Matrix.isRepresentation.toEnd_exists_mem_ideal A m hm θ I hθ
  have hdeg : N.1.charpoly.natDegree = n := by simp
  have h0 : aeval θ N.1.charpoly = 0 := by
    rw [← hN, Polynomial.aeval_algHom_apply,
      ← map_zero (Matrix.isRepresentation.toEnd A m hm)]
    congr 1
    ext1
    rw [Polynomial.aeval_subalgebra_coe, Matrix.aeval_self_charpoly, Subalgebra.coe_zero]
  have hlead : N.1.charpoly.coeff n = 1 := by
    have := N.1.charpoly_monic.coeff_natDegree
    rwa [hdeg] at this
  refine ⟨fun i => if i < n then N.1.charpoly.coeff i else 0, fun i => ?_, ?_⟩
  · by_cases hi : i < n
    · simp only [hi, ite_true]
      have := Matrix.coeff_charpoly_mem_ideal_pow h i
      rw [Fintype.card_fin] at this
      exact Ideal.pow_le_self (by omega) this
    · simp [hi]
  · rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul, add_comm] at h0
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

section Criteria

variable (A : Type u) {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

 

@[book "thm:intx-integral-criteria"]
theorem intx_integral_criteria (b : B) :
    List.TFAE [IsIntegral A b,
      Module.Finite A (Algebra.adjoin A {b}),
      ∃ C : Subalgebra A B, Algebra.adjoin A {b} ≤ C ∧ Module.Finite A C,
      ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module A M) (_ : Module (Algebra.adjoin A {b}) M)
        (_ : IsScalarTower A (Algebra.adjoin A {b}) M),
        Module.Finite A M ∧ ∀ y : Algebra.adjoin A {b}, (∀ m : M, y • m = 0) → y = 0] := by
  tfae_have 1 → 2 := fun h => Algebra.finite_adjoin_simple_of_isIntegral h
  tfae_have 2 → 3 := fun h => ⟨_, le_rfl, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨C, hC, h⟩
    have hb : b ∈ C := hC (Algebra.self_mem_adjoin_singleton A b)
    exact (isIntegral_algHom_iff C.val Subtype.val_injective).mpr
      (IsIntegral.of_finite A (⟨b, hb⟩ : C))
  tfae_have 2 → 4 := fun h =>
    ⟨Algebra.adjoin A {b}, inferInstance, inferInstance, inferInstance, inferInstance, h,
      fun y hy => by simpa using hy 1⟩
  tfae_have 4 → 1 := by
    rintro ⟨M, _, _, _, _, _, h⟩
    let f : Algebra.adjoin A {b} →ₐ[A] Module.End A M := Algebra.lsmul A A M
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).mpr fun y hy => h y fun m => ?_
      exact LinearMap.congr_fun hy m
    have h1 : IsIntegral A (⟨b, Algebra.self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b}) :=
      (isIntegral_algHom_iff f hf).mp (Algebra.IsIntegral.isIntegral _)
    exact (isIntegral_algHom_iff (Algebra.adjoin A {b}).val Subtype.val_injective).mpr h1
  tfae_finish

 

@[book "prop:intx-tower"]
theorem intx_tower (C : Type w) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
    (Module.Finite A B → Algebra.IsIntegral A B) ∧
      (∀ (n : ℕ) (b : Fin n → B), (∀ i, IsIntegral A (b i)) →
        Module.Finite A (Algebra.adjoin A (Set.range b))) ∧
      (∃ S : Subring B, (∀ b, b ∈ S ↔ IsIntegral A b) ∧ ∀ a, algebraMap A B a ∈ S) ∧
      (Algebra.IsIntegral A B → Algebra.IsIntegral B C → Algebra.IsIntegral A C) := by
  refine ⟨fun _ => Algebra.IsIntegral.of_finite A B, fun n b h => ?_, ?_, fun _ _ => ?_⟩
  · exact Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b)
      (by rintro _ ⟨i, rfl⟩; exact h i)
  · exact ⟨(integralClosure A B).toSubring, fun _ => Iff.rfl,
      fun a => (integralClosure A B).algebraMap_mem a⟩
  · exact Algebra.IsIntegral.trans B

end Criteria

 

 

@[book "def:intx-closure"]
abbrev intxClosure (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Subalgebra A B :=
  integralClosure A B

 

@[book "def:intx-normal"]
abbrev IntxNormal (A : Type u) [CommRing A] : Prop := IsDomain A ∧ IsIntegrallyClosed A

 

theorem intx_normal_iff (A : Type u) [CommRing A] [IsDomain A] :
    IntxNormal A ↔ ∀ x : FractionRing A, IsIntegral A x → ∃ a, algebraMap A _ a = x :=
  ⟨fun h _ hx => (isIntegrallyClosed_iff (FractionRing A)).mp h.2 hx,
    fun h => ⟨inferInstance, (isIntegrallyClosed_iff (FractionRing A)).mpr fun {x} hx => h x hx⟩⟩

 
@[book "prop:intx-ufd-normal"]
theorem intx_ufd_normal (A : Type u) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] :
    IntxNormal A :=
  ⟨inferInstance, inferInstance⟩

 

@[book "lem:intx-minpoly"]
theorem intx_minpoly (A : Type u) (K : Type v) (L : Type w) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] (b : L) (hb : IsIntegral A b) :
    IsAlgebraic K b ∧ ∃ g : A[X], g.map (algebraMap A K) = minpoly K b := by
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  exact ⟨hb.tower_top.isAlgebraic,
    minpoly A b, (minpoly.isIntegrallyClosed_eq_field_fractions' K hb).symm⟩

section Quadratic

open QuadraticAlgebra

 

private theorem intx_quadratic_aux {L : Type u} [Field L] [CharZero L] (a b : ℤ)
    (h : Int.IsFundamentalDiscr (discr a b)) (hsq : ¬ IsSquare (discr (a : ℚ) (b : ℚ))) (t : L)
    (ht : t * t = (a : L) + b * t) (htop : ∀ x : L, ∃ p q : ℚ, x = p + q * t) :
    integralClosure ℤ L = Algebra.adjoin ℤ {t} := by
  have : Fact (¬ IsSquare (discr (a : ℚ) (b : ℚ))) := ⟨hsq⟩
  have hF : IsField (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) := isField_iff_not_isSquare_discr.mpr hsq
  let f : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] L :=
    QuadraticAlgebra.lift ⟨t, by rw [ht]; simp [Algebra.smul_def]⟩
  have hfa : ∀ z, f z = (z.re : L) + z.im * t := fun z => by
    simp [f, Algebra.smul_def]
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun z hz => ?_
    by_contra h0
    obtain ⟨w, hw⟩ := hF.mul_inv_cancel h0
    have h1 := congrArg f hw
    rw [map_mul, hz, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hcl := (QuadraticAlgebra.Int.isIntegralClosure_iff (a := a) (b := b)).mpr h
  have hint : ∀ z, IsIntegral ℤ (f z) ↔ IsIntegral ℤ z := fun z =>
    isIntegral_algHom_iff (f.restrictScalars ℤ) hf
  apply le_antisymm
  · intro x hx
    obtain ⟨p, q, rfl⟩ := htop x
    have h1 : (p : L) + q * t = f ⟨p, q⟩ := (hfa ⟨p, q⟩).symm
    rw [mem_integralClosure_iff, h1, hint] at hx
    obtain ⟨w, hw⟩ := (IsIntegralClosure.isIntegral_iff (A := QuadraticAlgebra ℤ a b)).mp hx
    have hre : (w.re : ℚ) = p := by simpa using congrArg QuadraticAlgebra.re hw
    have him : (w.im : ℚ) = q := by simpa using congrArg QuadraticAlgebra.im hw
    rw [← hre, ← him]
    push_cast
    exact add_mem (intCast_mem _ _)
      (mul_mem (intCast_mem _ _) (Algebra.self_mem_adjoin_singleton ℤ t))
  · refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    have h1 : t = f ⟨0, 1⟩ := by simp [hfa]
    rw [SetLike.mem_coe, mem_integralClosure_iff, h1, hint]
    refine (IsIntegralClosure.isIntegral_iff (A := QuadraticAlgebra ℤ a b)).mpr ⟨⟨0, 1⟩, ?_⟩
    ext <;> simp

 

@[book "prop:intx-quadratic"]
theorem intx_quadratic (L : Type u) [Field L] [CharZero L] (d : ℤ) (hd : Squarefree d)
    (h1 : d ≠ 1) (s : L) (hs : s ^ 2 = d) (hL : IntermediateField.adjoin ℚ {s} = ⊤) :
    ((d % 4 = 2 ∨ d % 4 = 3) → integralClosure ℤ L = Algebra.adjoin ℤ {s}) ∧
      (d % 4 = 1 → integralClosure ℤ L = Algebra.adjoin ℤ {(1 + s) / 2}) := by
  have hnot : ¬ IsSquare (d : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨m, rfl⟩
    obtain h | h := Int.isUnit_iff.mp (hd m dvd_rfl) <;> exact h1 (by rw [h]; rfl)
  have hdec : ∀ x : L, ∃ p q : ℚ, x = p + q * s := by
    let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] L :=
      QuadraticAlgebra.lift ⟨s, by rw [← pow_two, hs]; simp [Algebra.smul_def]⟩
    have hint : IsIntegral ℚ s := by
      refine ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      change aeval s (X ^ 2 - C (d : ℚ)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, hs]
      simp
    intro x
    have hx : x ∈ Algebra.adjoin ℚ {s} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hL]
      trivial
    have hle : Algebra.adjoin ℚ {s} ≤ f.range :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨⟨0, 1⟩, by simp [f]⟩)
    obtain ⟨z, hz⟩ := hle hx
    refine ⟨z.re, z.im, ?_⟩
    rw [← hz]
    simp [f, Algebra.smul_def]
  constructor
  · intro h
    refine intx_quadratic_aux d 0 ?_ ?_ s ?_ hdec
    · rw [show discr d 0 = 4 * d by simp [discr_def]]
      exact Int.isFundamentalDiscr_four_mul.mpr ⟨hd, h⟩
    · rintro ⟨r, hr⟩
      refine hnot ⟨r / 2, ?_⟩
      rw [discr_def] at hr
      push_cast at hr
      linear_combination hr / 4
    · rw [← pow_two, hs]
      simp
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, d = 4 * m + 1 := ⟨d / 4, by omega⟩
    have hdL : (d : L) = 4 * m + 1 := by rw [hm]; push_cast; ring
    refine intx_quadratic_aux m 1 ?_ ?_ ((1 + s) / 2) ?_ fun x => ?_
    · rw [show discr m 1 = 4 * m + 1 by rw [discr_def]; ring]
      exact Int.isFundamentalDiscr_four_mul_add_one.mpr (hm ▸ hd)
    · have : discr (m : ℚ) ((1 : ℤ) : ℚ) = d := by
        rw [discr_def, hm]
        push_cast
        ring
      rwa [this]
    · rw [hdL] at hs
      push_cast
      linear_combination hs / 4
    · obtain ⟨p, q, rfl⟩ := hdec x
      refine ⟨p - q, 2 * q, ?_⟩
      push_cast
      ring

end Quadratic

 

theorem intx_closure_localization {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) (x : Localization (Algebra.algebraMapSubmonoid B S)) :
    IsIntegral (Localization S) x ↔ ∃ c ∈ integralClosure A B, ∃ s ∈ S,
      x * algebraMap B _ (algebraMap A B s) = algebraMap B _ c := by
  let B' := Localization (Algebra.algebraMapSubmonoid B S)
  have htow : ∀ a : A, algebraMap B B' (algebraMap A B a) =
      algebraMap (Localization S) B' (algebraMap A (Localization S) a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  constructor
  · intro hx
    obtain ⟨⟨y, _, m₁, hm₁, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B S) x
    obtain ⟨⟨m₂, hm₂⟩, hm₂s⟩ := IsIntegral.exists_multiple_integral_of_isLocalization S _ hx
    simp only [Submonoid.smul_def, Algebra.smul_def] at hm₂s
    obtain ⟨m₃, hm₃, hm₃s⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map (Sₘ := B')
      S (x := m₂ • y) <| by
        simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] at e ⊢
        rw [← e, ← mul_assoc]
        exact hm₂s.mul (.algebraMap (Algebra.IsIntegral.isIntegral _))
    refine ⟨_, hm₃s, m₃ * (m₂ * m₁), mul_mem hm₃ (mul_mem hm₂ hm₁), ?_⟩
    simp only [Algebra.smul_def, map_mul] at e ⊢
    rw [← e]
    ring
  · rintro ⟨c, hc, s, hs, h⟩
    have h1 : IsIntegral (Localization S) (algebraMap B B' c) :=
      ((mem_integralClosure_iff A B).mp hc |>.algebraMap).tower_top
    have h2 : algebraMap (Localization S) B' (Localization.mk 1 ⟨s, hs⟩) *
        algebraMap B B' (algebraMap A B s) = 1 := by
      rw [htow, ← map_mul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
      simp
    have h3 : x = algebraMap (Localization S) B' (Localization.mk 1 ⟨s, hs⟩) *
        algebraMap B B' c := by
      rw [← h]
      linear_combination -x * h2
    rw [h3]
    exact isIntegral_algebraMap.mul h1

 

@[book "prop:intx-normal-local"]
theorem intx_normal_local (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    (∀ (S : Submonoid A) (x : Localization (Algebra.algebraMapSubmonoid B S)),
      IsIntegral (Localization S) x ↔ ∃ c ∈ integralClosure A B, ∃ s ∈ S,
        x * algebraMap B _ (algebraMap A B s) = algebraMap B _ c) ∧
      (IsDomain A → List.TFAE [IsIntegrallyClosed A,
        ∀ (p : Ideal A) [p.IsPrime], IsIntegrallyClosed (Localization.AtPrime p),
        ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m)]) := by
  refine ⟨fun S x => intx_closure_localization S x, fun _ => ?_⟩
  tfae_have 1 → 2 := fun _ p _ =>
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  tfae_have 2 → 3 := fun h m _ => h m
  tfae_have 3 → 1 := fun h => IsIntegrallyClosed.of_localization_maximal fun p _ _ => h p
  tfae_finish

 

 
@[book "def:intx-lying-over"]
def IntxLyingOver (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ p : Ideal A, p.IsPrime → ∃ q : Ideal B, q.IsPrime ∧ q.under A = p

 

@[book "def:intx-lying-over"]
def IntxGoingUp (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ p p' : Ideal A, p.IsPrime → p'.IsPrime → p ≤ p' → ∀ q : Ideal B, q.IsPrime → q.under A = p →
    ∃ q' : Ideal B, q'.IsPrime ∧ q ≤ q' ∧ q'.under A = p'

 

@[book "def:intx-lying-over"]
def IntxGoingDown (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ p' p : Ideal A, p'.IsPrime → p.IsPrime → p' ≤ p → ∀ q : Ideal B, q.IsPrime → q.under A = p →
    ∃ q' : Ideal B, q'.IsPrime ∧ q' ≤ q ∧ q'.under A = p'

 

@[book "def:intx-lying-over"]
def IntxIncomparability (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ q q' : Ideal B, q.IsPrime → q'.IsPrime → q ≤ q' → q.under A = q'.under A → q = q'

section Primes

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

 

@[book "prop:intx-field"]
theorem intx_field [FaithfulSMul A B] :
    (IsDomain A → IsDomain B → (IsField A ↔ IsField B)) ∧
      ∀ q : Ideal B, q.IsPrime → (q.IsMaximal ↔ (q.under A).IsMaximal) :=
  ⟨fun _ _ => Algebra.IsIntegral.isField_iff_isField (FaithfulSMul.algebraMap_injective A B),
    fun q _ => ⟨fun _ => Ideal.isMaximal_under_of_isIntegral_of_isMaximal q,
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under q⟩⟩

 
@[book "thm:intx-lying-over"]
theorem intx_lying_over [FaithfulSMul A B] : IntxLyingOver A B := by
  intro p _
  obtain ⟨q, -, hq, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) (by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
    exact bot_le)
  exact ⟨q, hq, h⟩

 

@[book "prop:intx-incomparability"]
theorem intx_incomparability : IntxIncomparability A B := by
  intro q q' _ _ hle h
  by_contra hne
  exact (Ideal.IsIntegral.under_lt_under (R := A) (lt_of_le_of_ne hle hne)).ne h

 
@[book "thm:intx-going-up"]
theorem intx_going_up : IntxGoingUp A B := by
  intro p p' _ _ hp q _ hq
  obtain ⟨q', h1, h2, h3⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p' q (hq.le.trans hp)
  exact ⟨q', h2, h1, h3⟩

 

@[book "cor:intx-dimension"]
theorem intx_dimension [FaithfulSMul A B] : prspDim B = prspDim A := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
    intro q q' h
    exact Ideal.IsIntegral.under_lt_under (R := A) (I := q.asIdeal) (J := q'.asIdeal) h
  · refine iSup_le fun l => ?_
    obtain ⟨q, _, hq⟩ := intx_lying_over A B l.head.asIdeal l.head.isPrime
    have : q.LiesOver l.head.asIdeal := ⟨hq.symm⟩
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

end Primes

 

 

def IntxIdealEquation {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (y : B) : Prop :=
  ∃ f : A[X], f.Monic ∧ 1 ≤ f.natDegree ∧ (∀ i < f.natDegree, f.coeff i ∈ I) ∧ aeval y f = 0

 

@[book "lem:intx-ideal-integral"]
theorem intx_ideal_integral {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Nontrivial A] (I : Ideal A) (y : B)
    (hy : y ∈ I.map (algebraMap A B)) : IntxIdealEquation I y := by
  obtain ⟨f, hf, h0, h⟩ := exists_monic_aeval_eq_zero_forall_mem_of_mem_map hy
  refine ⟨f * X, hf.mul monic_X, ?_, fun i hi => ?_, by simp [h0]⟩
  · rw [natDegree_mul_X hf.ne_zero]
    omega
  · rw [natDegree_mul_X hf.ne_zero] at hi
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_mul_X]
      exact h i (by omega)

 

@[book "lem:intx-minpoly-ideal"]
theorem intx_minpoly_ideal (A : Type u) (K : Type v) (L : Type w) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] (p : Ideal A) [p.IsPrime] (y : L)
    (hy : IntxIdealEquation p y) :
    ∀ i < (minpoly K y).natDegree, ∃ u ∈ p, algebraMap A K u = (minpoly K y).coeff i := by
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  obtain ⟨f, hf, -, hp, h0⟩ := hy
  have hint : IsIntegral A y := ⟨f, hf, h0⟩
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' K hint
  intro i hi
  rw [he, (minpoly.monic hint).natDegree_map] at hi
  refine ⟨(minpoly A y).coeff i, ?_, by rw [he, coeff_map]⟩
  have h1 := Polynomial.coeff_mem_radical_span_coeff_of_dvd f (minpoly A y) hf (minpoly.monic hint)
    (minpoly.isIntegrallyClosed_dvd hint h0) i hi.ne
  have h2 : Ideal.span {a | ∃ i < f.natDegree, f.coeff i = a} ≤ p := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hp j hj
  exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr h2 (by simpa using h1)

 

@[book "thm:intx-going-down"]
theorem intx_going_down (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] [IsDomain A] [IsDomain B] [Algebra.IsIntegral A B] [IsIntegrallyClosed A] :
    IntxGoingDown A B := by
  intro p' p _ _ hp q _ hq
  have : q.LiesOver p := ⟨hq.symm⟩
  obtain ⟨q', h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p') q hp
  exact ⟨q', h2, h1, h3.over.symm⟩

 

section Gaussian

 
local notation "𝐢" => (Zsqrtd.sqrtd : GaussianInt)

 
private theorem intx_gauss_over (p : ℕ) [hp : Fact p.Prime] (q : Ideal GaussianInt)
    (hq : q.IsPrime) : q.under ℤ = Ideal.span {(p : ℤ)} ↔ (p : GaussianInt) ∈ q := by
  have hmem : (p : ℤ) ∈ q.under ℤ ↔ (p : GaussianInt) ∈ q := by
    rw [Ideal.under_def, Ideal.mem_comap]
    simp
  constructor
  · intro h
    rw [← hmem, h]
    exact Ideal.mem_span_singleton_self _
  · intro h
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_singleton_le_iff_mem]
    exact hmem.mpr h

 

private theorem intx_gauss_quotient (p : ℕ) (r : ℤ) (h : (p : ℤ) ∣ r ^ 2 + 1) :
    Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 - r} ≃+* ZMod p) := by
  have hr : (r : ZMod p) * r = ((-1 : ℤ) : ZMod p) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 + 1) p).mpr h
    push_cast at this ⊢
    linear_combination this
  let φ : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p), hr⟩
  have hφ : ∀ z, φ z = (z.re : ZMod p) + z.im * r := fun z => rfl
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(n : GaussianInt), by simp [hφ]⟩
  have hker : RingHom.ker φ = Ideal.span {(p : GaussianInt), 𝐢 - r} := by
    apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker, hφ] at hz
      have h1 : ((z.re + z.im * r : ℤ) : ZMod p) = 0 := by exact_mod_cast hz
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
      refine Ideal.mem_span_pair.mpr ⟨k, z.im, ?_⟩
      ext
      · simp
        linarith
      · simp
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · simp [hφ]
      · simp [hφ]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs)⟩

private theorem intx_gauss_maximal (p : ℕ) [Fact p.Prime] (I : Ideal GaussianInt)
    (h : Nonempty (GaussianInt ⧸ I ≃+* ZMod p)) : I.IsMaximal := by
  obtain ⟨e⟩ := h
  exact Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField (ZMod p)))

 
private theorem intx_gauss_two :
    (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {((2 : ℕ) : ℤ)} ↔
      q = Ideal.span {1 + 𝐢}) ∧
      Ideal.span {(2 : GaussianInt)} = Ideal.span {1 + 𝐢} ^ 2 ∧
      Nonempty (GaussianInt ⧸ Ideal.span {1 + 𝐢} ≃+* ZMod 2) := by
  have h1 : Ideal.span {((2 : ℕ) : GaussianInt), 𝐢 - ((1 : ℤ) : GaussianInt)} =
      Ideal.span {1 + 𝐢} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr ⟨1 - 𝐢, by ext <;> simp⟩
      · exact Ideal.mem_span_singleton.mpr ⟨𝐢, by ext <;> simp⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_pair.mpr ⟨1, 1, by ext <;> simp⟩
  have h2 : Nonempty (GaussianInt ⧸ Ideal.span {1 + 𝐢} ≃+* ZMod 2) := by
    rw [← h1]
    exact intx_gauss_quotient 2 1 (by norm_num)
  have h3 := intx_gauss_maximal 2 _ h2
  have h4 : ((1 : GaussianInt) + 𝐢) ^ 2 = 2 * 𝐢 := by
    rw [pow_two]
    ext <;> simp
  refine ⟨fun q => ⟨fun ⟨hq, h⟩ => ?_, ?_⟩, ?_, h2⟩
  · rw [intx_gauss_over 2 q hq] at h
    refine (h3.eq_of_le hq.ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem]
    refine hq.mem_of_pow_mem 2 ?_
    rw [h4]
    exact q.mul_mem_right _ (by simpa using h)
  · rintro rfl
    refine ⟨h3.isPrime, (intx_gauss_over 2 _ h3.isPrime).mpr ?_⟩
    exact Ideal.mem_span_singleton.mpr ⟨1 - 𝐢, by ext <;> simp⟩
  · rw [Ideal.span_singleton_pow, h4]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨-𝐢, by ext <;> simp⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨𝐢, rfl⟩

 
private theorem intx_gauss_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 4 = 3) :
    (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {(p : ℤ)} ↔
      q = Ideal.span {(p : GaussianInt)}) ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt)} ≃+* GaloisField p 2) := by
  have hpr := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hmax : (Ideal.span {(p : GaussianInt)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
  constructor
  · intro q
    constructor
    · rintro ⟨hq, h⟩
      rw [intx_gauss_over p q hq] at h
      refine (hmax.eq_of_le hq.ne_top ?_).symm
      rwa [Ideal.span_singleton_le_iff_mem]
    · rintro rfl
      exact ⟨hmax.isPrime,
        (intx_gauss_over p _ hmax.isPrime).mpr (Ideal.mem_span_singleton_self _)⟩
  · let φ : GaussianInt →+ ZMod p × ZMod p :=
      { toFun := fun z => (z.re, z.im)
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hφ : Function.Surjective φ := by
      rintro ⟨x, y⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨⟨m, n⟩, rfl⟩
    have hker : (Ideal.span {(p : GaussianInt)}).toAddSubgroup = φ.ker := by
      ext z
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, AddMonoidHom.mem_ker]
      have h1 : φ z = 0 ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
        rw [Prod.ext_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        rfl
      rw [h1]
      exact_mod_cast Zsqrtd.intCast_dvd (p : ℤ) z
    have hcard : Nat.card (GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) = p ^ 2 := by
      have h1 : Nat.card (GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) =
          (Ideal.span {(p : GaussianInt)}).toAddSubgroup.index := rfl
      rw [h1, hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hφ]
      simp [pow_two]
    let := Ideal.Quotient.field (Ideal.span {(p : GaussianInt)})
    have hchar : CharP (GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) p := by
      refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : GaussianInt)}))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let := ZMod.algebra (GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) p
    exact ⟨(GaloisField.algEquivGaloisField p 2 hcard).toRingEquiv⟩

 
private theorem intx_gauss_one (p : ℕ) [hp : Fact p.Prime] (h1 : p % 4 = 1) (r : ℤ)
    (hr : (p : ℤ) ∣ r ^ 2 + 1) :
    (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {(p : ℤ)} ↔
      q = Ideal.span {(p : GaussianInt), 𝐢 - r} ∨ q = Ideal.span {(p : GaussianInt), 𝐢 + r}) ∧
      Ideal.span {(p : GaussianInt), 𝐢 - r} ≠ Ideal.span {(p : GaussianInt), 𝐢 + r} ∧
      Ideal.span {(p : GaussianInt)} =
        Ideal.span {(p : GaussianInt), 𝐢 - r} * Ideal.span {(p : GaussianInt), 𝐢 + r} ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 - r} ≃+* ZMod p) ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 + r} ≃+* ZMod p) := by
  have e1 := intx_gauss_quotient p r hr
  have e2 : Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 + r} ≃+* ZMod p) := by
    have h : Ideal.span {(p : GaussianInt), 𝐢 - ((-r : ℤ) : GaussianInt)} =
        Ideal.span {(p : GaussianInt), 𝐢 + r} := by rw [Int.cast_neg, sub_neg_eq_add]
    rw [← h]
    exact intx_gauss_quotient p (-r) (by simpa using hr)
  have m1 := intx_gauss_maximal p _ e1
  have m2 := intx_gauss_maximal p _ e2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hcop : IsCoprime (p : ℤ) (2 * r) := by
    refine (Prime.coprime_iff_not_dvd hpZ).mpr fun h => ?_
    rcases hpZ.dvd_or_dvd h with h | h
    · have := Int.le_of_dvd (by norm_num) h
      have := hp.out.two_le
      omega
    · have h2 : (p : ℤ) ∣ 1 := by
        have := dvd_sub hr (h.trans (dvd_pow_self r two_ne_zero))
        simpa using this
      exact hpZ.not_isUnit (isUnit_of_dvd_one h2)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : GaussianInt) * p + v * (2 * r) = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : GaussianInt)) huv
  obtain ⟨k, hk⟩ := hr
  have hk' : (r : GaussianInt) ^ 2 + 1 = p * k := by
    exact_mod_cast congrArg (fun z : ℤ => (z : GaussianInt)) hk
  have hii : 𝐢 * 𝐢 = -1 := by ext <;> simp
  have a1 : (p : GaussianInt) ∈ Ideal.span {(p : GaussianInt), 𝐢 - r} :=
    Ideal.subset_span (by simp)
  have a2 : 𝐢 - r ∈ Ideal.span {(p : GaussianInt), 𝐢 - r} := Ideal.subset_span (by simp)
  have b1 : (p : GaussianInt) ∈ Ideal.span {(p : GaussianInt), 𝐢 + r} :=
    Ideal.subset_span (by simp)
  have b2 : 𝐢 + r ∈ Ideal.span {(p : GaussianInt), 𝐢 + r} := Ideal.subset_span (by simp)
  have hprod : Ideal.span {(p : GaussianInt)} =
      Ideal.span {(p : GaussianInt), 𝐢 - r} * Ideal.span {(p : GaussianInt), 𝐢 + r} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have h : u * (p * p) + v * (p * (𝐢 + r)) - v * ((𝐢 - r) * p) = (p : GaussianInt) := by
        linear_combination (p : GaussianInt) * huv'
      have key := Ideal.sub_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ (u : GaussianInt) (Ideal.mul_mem_mul a1 b1))
          (Ideal.mul_mem_left _ (v : GaussianInt) (Ideal.mul_mem_mul a1 b2)))
        (Ideal.mul_mem_left _ (v : GaussianInt) (Ideal.mul_mem_mul a2 b1))
      rwa [h] at key
    · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
      · exact Ideal.mem_span_singleton.mpr ⟨-k, by linear_combination hii - hk'⟩
  refine ⟨fun q => ⟨fun ⟨hq, h⟩ => ?_, ?_⟩, fun h => ?_, hprod, e1, e2⟩
  · rw [intx_gauss_over p q hq, ← Ideal.span_singleton_le_iff_mem, hprod, hq.mul_le] at h
    exact h.imp (fun h => (m1.eq_of_le hq.ne_top h).symm) fun h => (m2.eq_of_le hq.ne_top h).symm
  · rintro (rfl | rfl)
    · exact ⟨m1.isPrime, (intx_gauss_over p _ m1.isPrime).mpr a1⟩
    · exact ⟨m2.isPrime, (intx_gauss_over p _ m2.isPrime).mpr b1⟩
  · refine m1.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← h] at b2
    rw [show (1 : GaussianInt) = u * p + v * ((𝐢 + r) - (𝐢 - r)) by linear_combination -huv']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ a1)
      (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ b2 a2))

 

@[book "prop:intx-gaussian-fibres"]
theorem intx_gaussian_fibres (p : ℕ) [Fact p.Prime] :
    (p = 2 → (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {(p : ℤ)} ↔
        q = Ideal.span {1 + 𝐢}) ∧
      Ideal.span {(p : GaussianInt)} = Ideal.span {1 + 𝐢} ^ 2 ∧
      Nonempty (GaussianInt ⧸ Ideal.span {1 + 𝐢} ≃+* ZMod p)) ∧
    (p % 4 = 3 → (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {(p : ℤ)} ↔
        q = Ideal.span {(p : GaussianInt)}) ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt)} ≃+* GaloisField p 2)) ∧
    (p % 4 = 1 → ∀ r : ℤ, (p : ℤ) ∣ r ^ 2 + 1 →
      (∀ q : Ideal GaussianInt, q.IsPrime ∧ q.under ℤ = Ideal.span {(p : ℤ)} ↔
        q = Ideal.span {(p : GaussianInt), 𝐢 - r} ∨ q = Ideal.span {(p : GaussianInt), 𝐢 + r}) ∧
      Ideal.span {(p : GaussianInt), 𝐢 - r} ≠ Ideal.span {(p : GaussianInt), 𝐢 + r} ∧
      Ideal.span {(p : GaussianInt)} =
        Ideal.span {(p : GaussianInt), 𝐢 - r} * Ideal.span {(p : GaussianInt), 𝐢 + r} ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 - r} ≃+* ZMod p) ∧
      Nonempty (GaussianInt ⧸ Ideal.span {(p : GaussianInt), 𝐢 + r} ≃+* ZMod p)) := by
  refine ⟨?_, intx_gauss_three p, intx_gauss_one p⟩
  rintro rfl
  simpa using! intx_gauss_two

end Gaussian

 

section Finite

variable (A : Type u) (K : Type v) (L : Type w) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

 

@[book "lem:intx-denominators"]
theorem intx_denominators [Algebra.IsAlgebraic K L] :
    (∀ y : L, ∃ a : A, a ≠ 0 ∧ IsIntegral A (a • y)) ∧
      ∃ (ι : Type w) (b : Module.Basis ι K L), ∀ i, b i ∈ integralClosure A L := by
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have := Algebra.IsAlgebraic.trans A K L
  have h : ∀ y : L, ∃ a : A, a ≠ 0 ∧ IsIntegral A (a • y) := fun y =>
    (Algebra.IsAlgebraic.isAlgebraic (R := A) y).exists_integral_multiple
  refine ⟨h, ?_⟩
  choose a ha hint using h
  let b := Module.Basis.ofVectorSpace K L
  have hu : ∀ i, IsUnit (algebraMap A K (a (b i))) := fun i =>
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (ha _)))
  refine ⟨_, b.isUnitSMul hu, fun i => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, mem_integralClosure_iff, algebraMap_smul]
  exact hint _

omit [IsDomain A] in
 

@[book "lem:intx-trace-integral"]
theorem intx_trace_integral [IsIntegrallyClosed A] [FiniteDimensional K L] (y : L)
    (hy : IsIntegral A y) : ∃ a : A, algebraMap A K a = Algebra.trace K L y :=
  IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hy)

omit [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [CommRing A] [IsDomain A] in
 

@[book "lem:intx-trace-form"]
theorem intx_trace_form [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) : Algebra.discr K b ≠ 0 := by
  have := b.finiteDimensional_of_finite
  exact Algebra.discr_not_zero_of_basis K b

 

@[book "thm:intx-finite-closure"]
theorem intx_finite_closure [IsIntegrallyClosed A] [IsNoetherianRing A] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite A (integralClosure A L) ∧ IsNoetherianRing (integralClosure A L) :=
  ⟨IsIntegralClosure.finite A K L _, IsIntegralClosure.isNoetherianRing A K L _⟩

end Finite

 

 
private theorem intx_discr_quadratic (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = b ^ 2 + 4 * a := by
  have htr : ∀ z : QuadraticAlgebra ℤ a b,
      Algebra.trace ℤ (QuadraticAlgebra ℤ a b) z = 2 * z.re + b * z.im := by
    intro z
    rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul]
    simp [QuadraticAlgebra.basis]
    ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htr]
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

 

private theorem intx_trace_subring {R : Type u} [CommRing R] (R' : Subalgebra ℤ R) {ι : Type v}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ R) (b' : Module.Basis ι ℤ R')
    (hdet : (LinearMap.toMatrix b' b R'.val.toLinearMap).det ≠ 0) (x : R') :
    Algebra.trace ℤ R' x = Algebra.trace ℤ R (x : R) := by
  let P := LinearMap.toMatrix b' b R'.val.toLinearMap
  have h : P * Algebra.leftMulMatrix b' x = Algebra.leftMulMatrix b (x : R) * P := by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      ← LinearMap.toMatrix_comp b' b' b, ← LinearMap.toMatrix_comp b' b b]
    congr 1
  rw [Algebra.trace_eq_matrix_trace b', Algebra.trace_eq_matrix_trace b]
  refine mul_left_cancel₀ hdet ?_
  have h1 : (P.adjugate * (P * Algebra.leftMulMatrix b' x)).trace =
      P.det * (Algebra.leftMulMatrix b' x).trace := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  have h2 : (P.adjugate * (Algebra.leftMulMatrix b (x : R) * P)).trace =
      P.det * (Algebra.leftMulMatrix b (x : R)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [← h1, h, h2]

 

@[book "prop:intx-discriminant"]
theorem intx_discriminant :
    (∀ d : ℤ, Algebra.discr ℤ (QuadraticAlgebra.basis d 0) = 4 * d) ∧
      (∀ d : ℤ, d % 4 = 1 → Algebra.discr ℤ (QuadraticAlgebra.basis ((d - 1) / 4) 1) = d) ∧
      ∀ (R : Type u) [CommRing R] (R' : Subalgebra ℤ R) (n : ℕ) (b : Module.Basis (Fin n) ℤ R)
        (b' : Module.Basis (Fin n) ℤ R'),
        Algebra.discr ℤ b' =
          (Nat.card (R ⧸ Subalgebra.toSubmodule R') : ℤ) ^ 2 * Algebra.discr ℤ b := by
  refine ⟨fun d => by rw [intx_discr_quadratic]; ring,
    fun d hd => by rw [intx_discr_quadratic]; omega, fun R _ R' n b b' => ?_⟩
  set P := LinearMap.toMatrix b' b R'.val.toLinearMap with hP
  have hP' : P = b.toMatrix fun i => (b' i : R) := by
    ext i j
    rw [hP, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
    rfl
  have hdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv ?_
    have h1 : R'.val.toLinearMap (b'.equivFun.symm v) = 0 := by
      apply b.equivFun.injective
      rw [map_zero, ← h]
      ext i
      have := LinearMap.toMatrix_mulVec_repr b' b R'.val.toLinearMap (b'.equivFun.symm v)
      have hv' : ⇑(b'.repr (b'.equivFun.symm v)) = v := b'.equivFun.apply_symm_apply v
      rw [hv'] at this
      exact (congrFun this i).symm
    have h2 : b'.equivFun.symm v = 0 := Subtype.val_injective (by simpa using h1)
    exact (LinearEquiv.map_eq_zero_iff _).mp h2
  have hidx : (Nat.card (R ⧸ Subalgebra.toSubmodule R') : ℤ) ^ 2 = P.det ^ 2 := by
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    have := Submodule.natAbs_det_basis_change b (Subalgebra.toSubmodule R')
      (b'.map (Subalgebra.toSubmoduleEquiv R').symm)
    rw [← this, Int.natCast_natAbs, sq_abs, Module.Basis.det_apply, hP']
    rfl
  have h1 : Algebra.discr ℤ b' = Algebra.discr ℤ fun i => (b' i : R) := by
    rw [Algebra.discr_def, Algebra.discr_def]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, intx_trace_subring R' b b' hdet]
    rfl
  have h2 := Algebra.discr_of_matrix_vecMul (A := ℤ) b P
  rw [hP', b.toMatrix_map_vecMul] at h2
  rw [h1, h2, hidx, hP']

end Math3.A7
```
-/

/-!
## A7 Chapter 6: The Nullstellensatz

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch06Nullstellensatz.lean) · 22 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 6 of A7 Commutative Algebra. The polynomial ring `k[x₁, …, xₙ]` is
`MvPolynomial (Fin n) k`, the set `V(J)` of the common zeros of an ideal is Mathlib's
`MvPolynomial.zeroLocus k J`, and the ideal `I(X)` of the polynomials that vanish on `X` is
`MvPolynomial.vanishingIdeal k X`. The transcendence degree is Mathlib's cardinal number
`Algebra.trdeg`.

All numbered definitions and statements of the chapter are stated here.

```text
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Math3.A7.Ch05IntegralExtensions

 

namespace Math3.A7

open MvPolynomial

universe u v w

 

 

@[book "def:nlst-affine-algebra"]
abbrev NlstAffineAlgebra (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] : Prop :=
  Algebra.FiniteType k A

 
theorem nlst_affine_iff (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    NlstAffineAlgebra k A ↔ ∃ (n : ℕ) (a : Fin n → A), Algebra.adjoin k (Set.range a) = ⊤ := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.card, fun i => (s.equivFin.symm i : A), ?_⟩
    rw [← hs]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  · rintro ⟨n, a, ha⟩
    exact ⟨⟨(Set.finite_range a).toFinset, by rw [Set.Finite.coe_toFinset, ha]⟩⟩

 

@[book "thm:nlst-zariski"]
theorem nlst_zariski (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [NlstAffineAlgebra k K] : FiniteDimensional k K :=
  finite_of_finite_type_of_isJacobsonRing k K

 

@[book "prop:nlst-residue-fields"]
theorem nlst_residue_fields (k : Type u) (B : Type v) [Field k] [CommRing B] [Algebra k B]
    [NlstAffineAlgebra k B] (n : Ideal B) [n.IsMaximal] :
    (FiniteDimensional k (B ⧸ n) ∧
      (IsAlgClosed k → Function.Bijective (algebraMap k (B ⧸ n)))) ∧
      ∀ (A : Type w) [CommRing A] [Algebra k A] (φ : A →ₐ[k] B), (n.comap φ).IsMaximal := by
  let := Ideal.Quotient.field n
  have hfin : FiniteDimensional k (B ⧸ n) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ n)
  refine ⟨⟨hfin, fun _ => IsAlgClosed.algebraMap_bijective_of_isIntegral⟩, fun A _ _ φ => ?_⟩
  let g : A →+* B ⧸ n := (Ideal.Quotient.mk n).comp (φ : A →+* B)
  have hg : g.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (algebraMap k A) g ?_
    have : g.comp (algebraMap k A) = algebraMap k (B ⧸ n) := by
      ext x
      change Ideal.Quotient.mk n (φ (algebraMap k A x)) = _
      rw [φ.commutes]
      rfl
    rw [this]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g hg (⊥ : Ideal (B ⧸ n))
  convert h using 1
  ext x
  change φ x ∈ n ↔ g x ∈ (⊥ : Ideal (B ⧸ n))
  rw [Ideal.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

 

 

private theorem nlst_zero (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) k)) (hJ : J ≠ ⊤) :
    (zeroLocus K J).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 := vanishingIdeal_zeroLocus_eq_radical (K := K) J
  rw [h, vanishingIdeal_empty] at h1
  exact hJ (Ideal.radical_eq_top.mp h1.symm)

 
private theorem nlst_no_zero (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (hf : ¬ ∃ a : Fin n → K, ∀ i, aeval a (f i) = 0) :
    ∃ g : Fin m → MvPolynomial (Fin n) k, 1 = ∑ i, g i * f i := by
  have h : Ideal.span (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨a, ha⟩ := nlst_zero k K _ h
    exact hf ⟨a, fun i => ha _ (Ideal.subset_span ⟨i, rfl⟩)⟩
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun (x := (1 : _)) (v := f)).mp
    (h ▸ Submodule.mem_top)
  exact ⟨g, hg.symm⟩

 

@[book "thm:nlst-weak"]
theorem nlst_weak (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) :
    Function.Bijective (fun a : Fin n → k =>
      (⟨vanishingIdeal k {a}, inferInstance⟩ : MaximalSpectrum (MvPolynomial (Fin n) k))) ∧
      (∀ J : Ideal (MvPolynomial (Fin n) k), J ≠ ⊤ → (zeroLocus k J).Nonempty) ∧
      ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) k),
        (¬ ∃ a : Fin n → k, ∀ i, eval a (f i) = 0) ↔
          ∃ g : Fin m → MvPolynomial (Fin n) k, 1 = ∑ i, g i * f i := by
  refine ⟨⟨fun a b h => ?_, fun m => ?_⟩, nlst_zero k k, fun m f => ⟨nlst_no_zero k k f, ?_⟩⟩
  · have h1 : vanishingIdeal k {a} = vanishingIdeal k {b} := congrArg MaximalSpectrum.asIdeal h
    funext i
    have h2 : (X i - C (b i) : MvPolynomial (Fin n) k) ∈ vanishingIdeal k {a} := by
      rw [h1, mem_vanishingIdeal_singleton_iff]
      simp
    rw [mem_vanishingIdeal_singleton_iff] at h2
    simpa [sub_eq_zero] using h2
  · obtain ⟨a, ha⟩ := eq_vanishingIdeal_singleton_of_isMaximal k m.isMaximal
    exact ⟨a, MaximalSpectrum.ext ha.symm⟩
  · rintro ⟨g, hg⟩ ⟨a, ha⟩
    have := congrArg (eval a) hg
    simp [ha] at this

 

@[book "cor:nlst-any-field"]
theorem nlst_any_field (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [IsAlgClosure k K] (n : ℕ) :
    (∀ m : Ideal (MvPolynomial (Fin n) k),
      m.IsMaximal ↔ ∃ a : Fin n → K, m = vanishingIdeal k {a}) ∧
      (∀ J : Ideal (MvPolynomial (Fin n) k), J ≠ ⊤ → (zeroLocus K J).Nonempty) ∧
      ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) k),
        (¬ ∃ a : Fin n → K, ∀ i, aeval a (f i) = 0) →
          ∃ g : Fin m → MvPolynomial (Fin n) k, 1 = ∑ i, g i * f i := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  refine ⟨fun m => ⟨fun hm => eq_vanishingIdeal_singleton_of_isMaximal K hm, ?_⟩,
    nlst_zero k K, fun m f => nlst_no_zero k K f⟩
  rintro ⟨a, rfl⟩
  let g : MvPolynomial (Fin n) k →+* K := (aeval a : MvPolynomial (Fin n) k →ₐ[k] K)
  have hg : g.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (algebraMap k (MvPolynomial (Fin n) k)) g ?_
    have : g.comp (algebraMap k (MvPolynomial (Fin n) k)) = algebraMap k K :=
      (aeval a : MvPolynomial (Fin n) k →ₐ[k] K).comp_algebraMap
    rw [this]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g hg (⊥ : Ideal K)
  convert h using 1
  ext f
  rw [mem_vanishingIdeal_singleton_iff, Ideal.mem_comap, Ideal.mem_bot]
  rfl

 

 
private theorem nlst_radical_test {R : Type u} [CommRing R] (J : Ideal R) (f : R) :
    f ∈ prspRadical J ↔
      (1 : Polynomial R) ∈
        J.map Polynomial.C ⊔ Ideal.span {1 - Polynomial.X * Polynomial.C f} := by
  constructor
  · rintro ⟨N, hN⟩
    have h1 : (1 : Polynomial (R)) =
        Polynomial.X ^ N * Polynomial.C (f ^ N) +
          (1 ^ N - (Polynomial.X * Polynomial.C f) ^ N) := by
      rw [mul_pow, one_pow, Polynomial.C_pow]
      ring
    have h2 := Ideal.add_mem (J.map Polynomial.C ⊔ Ideal.span {1 - Polynomial.X * Polynomial.C f})
      (Ideal.mul_mem_left _ (Polynomial.X ^ N)
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem Polynomial.C hN)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
        (sub_dvd_pow_sub_pow 1 (Polynomial.X * Polynomial.C f) N)))
    rwa [← h1] at h2
  · intro h
    let q := Ideal.Quotient.mk J
    let L := Localization.Away (q f)
    let ψ : Polynomial (R) →+* L :=
      Polynomial.eval₂RingHom ((algebraMap _ L).comp q) (IsLocalization.Away.invSelf (q f))
    have hker : J.map Polynomial.C ⊔ Ideal.span {1 - Polynomial.X * Polynomial.C f} ≤
        RingHom.ker ψ := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_) ?_
      · rw [Ideal.mem_comap, RingHom.mem_ker]
        simp [ψ, q, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        have := IsLocalization.Away.mul_invSelf (S := L) (q f)
        simp only [ψ, map_sub, map_one, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.eval₂_C, RingHom.comp_apply]
        rw [mul_comm, this, sub_self]
    have h1 : (1 : L) = 0 := by
      have := hker h
      rwa [RingHom.mem_ker, map_one] at this
    have h2 : algebraMap _ L (1 : R ⧸ J) = algebraMap _ L 0 := by
      rw [map_one, map_zero, h1]
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (q f)) L).mp h2
    refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    simpa [q] using hN

 

@[book "lem:nlst-rabinowitsch"]
theorem nlst_rabinowitsch (k : Type u) [Field k] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k) :
    f ∈ prspRadical J ↔
      (1 : Polynomial (MvPolynomial (Fin n) k)) ∈
        J.map Polynomial.C ⊔ Ideal.span {1 - Polynomial.X * Polynomial.C f} :=
  nlst_radical_test J f

 

@[book "thm:nlst-strong"]
theorem nlst_strong (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) :
    vanishingIdeal k (zeroLocus k J) = prspRadical J ∧
      ∀ f : MvPolynomial (Fin n) k, (∀ a ∈ zeroLocus k J, eval a f = 0) →
        ∃ N ≥ 1, f ^ N ∈ J := by
  refine ⟨vanishingIdeal_zeroLocus_eq_radical J, fun f hf => ?_⟩
  have h : f ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) J]
    exact fun a ha => hf a ha
  obtain ⟨N, hN⟩ := h
  exact ⟨N + 1, by omega, by rw [pow_succ]; exact J.mul_mem_right _ hN⟩

 
def NlstVariety {k : Type u} [Field k] {n : ℕ} (X : Set (Fin n → k)) : Prop :=
  ∃ J : Ideal (MvPolynomial (Fin n) k), X = zeroLocus k J

 

def NlstIrreducible {k : Type u} [Field k] {n : ℕ} (X : Set (Fin n → k)) : Prop :=
  NlstVariety X ∧ X.Nonempty ∧
    ∀ Y Z : Set (Fin n → k), NlstVariety Y → NlstVariety Z → X = Y ∪ Z → X = Y ∨ X = Z

section Varieties

variable {k : Type u} [Field k] {n : ℕ}

private theorem nlst_variety_eq {X : Set (Fin n → k)} (hX : NlstVariety X) :
    zeroLocus k (vanishingIdeal k X) = X := by
  obtain ⟨J, rfl⟩ := hX
  refine le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus J)) ?_
  exact zeroLocus_vanishingIdeal_le _

private theorem nlst_variety_le {X Y : Set (Fin n → k)} (hY : NlstVariety Y) :
    X ⊆ Y ↔ vanishingIdeal k Y ≤ vanishingIdeal k X := by
  refine ⟨fun h => vanishingIdeal_anti_mono h, fun h => ?_⟩
  rw [← nlst_variety_eq hY]
  exact le_zeroLocus_iff_le_vanishingIdeal.mpr h

private theorem nlst_irreducible_iff {X : Set (Fin n → k)} (hX : NlstVariety X) :
    NlstIrreducible X ↔ (vanishingIdeal k X).IsPrime := by
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
    · obtain ⟨a, ha⟩ := hne
      have h1 : (1 : MvPolynomial (Fin n) k) ∈ vanishingIdeal k X := htop ▸ Submodule.mem_top
      have := h1 a ha
      simp at this
    · have key : ∀ e : MvPolynomial (Fin n) k,
          X = zeroLocus k (vanishingIdeal k X ⊔ Ideal.span {e}) → e ∈ vanishingIdeal k X := by
        intro e he a ha
        rw [he] at ha
        exact ha e (Ideal.mem_sup_right (Ideal.mem_span_singleton_self e))
      have hsub : ∀ e : MvPolynomial (Fin n) k,
          zeroLocus k (vanishingIdeal k X ⊔ Ideal.span {e}) ⊆ X := fun e a ha => by
        rw [← nlst_variety_eq hX]
        exact fun p hp => ha p (Ideal.mem_sup_left hp)
      have hmem : ∀ (e : MvPolynomial (Fin n) k) (a : Fin n → k), a ∈ X → aeval a e = 0 →
          a ∈ zeroLocus k (vanishingIdeal k X ⊔ Ideal.span {e}) := by
        intro e a ha h0
        have : vanishingIdeal k X ⊔ Ideal.span {e} ≤ vanishingIdeal k {a} := by
          refine sup_le (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr ha)) ?_
          rw [Ideal.span_singleton_le_iff_mem, mem_vanishingIdeal_singleton_iff]
          exact h0
        exact fun p hp => (mem_vanishingIdeal_singleton_iff a p).mp (this hp)
      refine (h _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ (Set.Subset.antisymm (fun a ha => ?_)
        (Set.union_subset (hsub f) (hsub g)))).imp (key f) (key g)
      have h0 : aeval a f * aeval a g = 0 := by
        rw [← map_mul]
        exact hfg a ha
      exact (mul_eq_zero.mp h0).imp (hmem f a ha) (hmem g a ha)
  · intro hp
    refine ⟨hX, ?_, fun Y Z hY hZ h => ?_⟩
    · rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact hp.ne_top vanishingIdeal_empty
    · have hYX : Y ⊆ X := h ▸ Set.subset_union_left
      have hZX : Z ⊆ X := h ▸ Set.subset_union_right
      by_contra hcon
      rw [not_or] at hcon
      have h1 : ¬ vanishingIdeal k Y ≤ vanishingIdeal k X := fun hle =>
        hcon.1 (((nlst_variety_le hY).mpr hle).antisymm hYX)
      have h2 : ¬ vanishingIdeal k Z ≤ vanishingIdeal k X := fun hle =>
        hcon.2 (((nlst_variety_le hZ).mpr hle).antisymm hZX)
      obtain ⟨f, hf, hf'⟩ := IsConcreteLE.not_le_iff_exists.mp h1
      obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.mp h2
      refine (hp.mem_or_mem (x := f) (y := g) fun a ha => ?_).elim hf' hg'
      rw [map_mul]
      rw [h] at ha
      rcases ha with ha | ha
      · rw [hf a ha, zero_mul]
      · rw [hg a ha, mul_zero]

 

@[book "prop:nlst-varieties"]
theorem nlst_varieties [IsAlgClosed k] :
    (∀ X : Set (Fin n → k), NlstVariety X →
      (vanishingIdeal k X).IsRadical ∧ zeroLocus k (vanishingIdeal k X) = X) ∧
      (∀ J : Ideal (MvPolynomial (Fin n) k), J.IsRadical →
        NlstVariety (zeroLocus k J) ∧ vanishingIdeal k (zeroLocus k J) = J) ∧
      (∀ X Y : Set (Fin n → k), NlstVariety X → NlstVariety Y →
        (X ⊆ Y ↔ vanishingIdeal k Y ≤ vanishingIdeal k X)) ∧
      (∀ X : Set (Fin n → k), NlstVariety X →
        (NlstIrreducible X ↔ (vanishingIdeal k X).IsPrime)) ∧
      ∀ X : Set (Fin n → k), NlstVariety X →
        ((∃ a, X = {a}) ↔ (vanishingIdeal k X).IsMaximal) := by
  refine ⟨fun X hX => ⟨?_, nlst_variety_eq hX⟩, fun J hJ => ⟨⟨J, rfl⟩, ?_⟩,
    fun X Y _ hY => nlst_variety_le hY, fun X hX => nlst_irreducible_iff hX,
    fun X hX => ⟨?_, fun h => ?_⟩⟩
  · rintro f ⟨N, hN⟩ a ha
    have := hN a ha
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · rw [vanishingIdeal_zeroLocus_eq_radical]
    exact hJ.radical
  · rintro ⟨a, rfl⟩
    infer_instance
  · obtain ⟨a, ha⟩ := eq_vanishingIdeal_singleton_of_isMaximal k h
    refine ⟨a, ?_⟩
    have hsub : {a} ⊆ X := (nlst_variety_le hX).mpr ha.le
    refine Set.Subset.antisymm (fun b hb => ?_) hsub
    have : vanishingIdeal k {a} ≤ vanishingIdeal k {b} :=
      ha ▸ vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hb)
    funext i
    have h2 : (MvPolynomial.X i - C (a i) : MvPolynomial (Fin n) k) ∈ vanishingIdeal k {b} := by
      refine this ?_
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [mem_vanishingIdeal_singleton_iff] at h2
    simpa [sub_eq_zero] using h2

 
@[book "def:nlst-coordinate-ring"]
abbrev nlstCoordinateRing (X : Set (Fin n → k)) : Type u :=
  MvPolynomial (Fin n) k ⧸ vanishingIdeal k X

end Varieties

 

section Monic

open Polynomial in
 

private theorem nlst_leadingCoeff_sum {ι : Type v} {T : Type u} [CommRing T] (s : Finset ι)
    (u : ι → T) (M : ι → T[X]) (a : ι) (ha : a ∈ s) (hu : u a ≠ 0) (hM : ∀ b ∈ s, (M b).Monic)
    (hlt : ∀ b ∈ s, b ≠ a → (M b).natDegree < (M a).natDegree) :
    (∑ b ∈ s, Polynomial.C (u b) * M b).leadingCoeff = u a := by
  have hle : (∑ b ∈ s, Polynomial.C (u b) * M b).natDegree ≤ (M a).natDegree := by
    refine natDegree_sum_le_of_forall_le s _ fun b hb => (natDegree_C_mul_le _ _).trans ?_
    by_cases h : b = a
    · rw [h]
    · exact (hlt b hb h).le
  have hco : (∑ b ∈ s, Polynomial.C (u b) * M b).coeff (M a).natDegree = u a := by
    rw [finsetSum_coeff, Finset.sum_eq_single a]
    · rw [Polynomial.coeff_C_mul, (hM a ha).coeff_natDegree, mul_one]
    · intro b hb hne
      rw [Polynomial.coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hlt b hb hne), mul_zero]
    · exact fun h => absurd ha h
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hle (by rwa [hco]), hco]

 
private theorem nlst_digits (r : ℕ) : ∀ (n : ℕ) (a b : Fin n → ℕ), (∀ i, a i < r) →
    (∀ i, b i < r) → ∑ i, a i * r ^ (i : ℕ) = ∑ i, b i * r ^ (i : ℕ) → a = b
  | 0, a, b, _, _, _ => funext fun i => i.elim0
  | n + 1, a, b, ha, hb, h => by
    have hr : 0 < r := (Nat.zero_le _).trans_lt (ha 0)
    have hs : ∀ c : Fin (n + 1) → ℕ, ∑ i, c i * r ^ (i : ℕ) =
        c 0 + r * ∑ i : Fin n, c i.succ * r ^ (i : ℕ) := by
      intro c
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hs] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % r) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] using this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h)
    have h2 := nlst_digits r n (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _)
      (fun i => hb _) h1
    funext i
    refine Fin.cases h0 (fun j => congrFun h2 j) i

variable (k : Type u) [Field k] (n : ℕ)

 
private theorem nlst_subst (h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    (f : MvPolynomial (Fin (n + 1)) k) :
    finSuccEquiv k n (aeval h f) =
      ∑ d ∈ f.support, Polynomial.C (C (f.coeff d)) * ∏ i, finSuccEquiv k n (h i) ^ d i := by
  have h1 : finSuccEquiv k n (aeval h f) =
      aeval (fun i => finSuccEquiv k n (h i)) f :=
    comp_aeval_apply (f := h) (finSuccEquiv k n).toAlgHom f
  rw [h1, aeval_def, eval₂_eq']
  rfl

open Polynomial in
 
private theorem nlst_prod_linear {T : Type u} [CommRing T] (g : Fin (n + 1) → T[X])
    (hg : ∀ i, (g i).natDegree ≤ 1) (d : Fin (n + 1) → ℕ) (s : Finset (Fin (n + 1))) :
    (∏ i ∈ s, g i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, g i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff 1 ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (g a ^ d a).natDegree ≤ d a :=
      (natDegree_pow_le_of_le (d a) (hg a)).trans (by rw [mul_one])
    refine ⟨natDegree_mul_le_of_le h1 ih.1, ?_⟩
    have h2 : (g a ^ d a).coeff (d a) = (g a).coeff 1 ^ d a := by
      have := coeff_pow_of_natDegree_le (m := d a) (hg a)
      rwa [mul_one] at this
    rw [coeff_mul_add_eq_of_natDegree_le h1 ih.1, h2, ih.2]

 

private theorem nlst_point [Infinite k] (f : MvPolynomial (Fin (n + 1)) k) (hf : f ≠ 0) :
    ∃ c : Fin n → k,
      ∑ d ∈ f.support with ∑ i, d i = f.totalDegree,
        f.coeff d * ∏ i, (Fin.cons 1 c : Fin (n + 1) → k) i ^ d i ≠ 0 := by
  set e := f.totalDegree with he
  let F := homogeneousComponent e f
  have hF : F ≠ 0 := by
    obtain ⟨d, hd, hde⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      (fun s => s.sum fun _ e => e)
    intro h0
    have h1 : F.coeff d = f.coeff d := by
      rw [coeff_homogeneousComponent, ite_eq_left]
      rw [he, totalDegree, hde]
      rfl
    exact mem_support_iff.mp hd (by rw [← h1, h0]; simp)
  have heval : ∀ v : Fin (n + 1) → k, eval v F =
      ∑ d ∈ f.support with ∑ i, d i = e, f.coeff d * ∏ i, v i ^ d i := by
    intro v
    change eval v (homogeneousComponent e f) = _
    rw [homogeneousComponent_apply, map_sum]
    refine Finset.sum_congr ?_ fun d _ => ?_
    · ext d
      simp [Finsupp.degree_eq_sum]
    · rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  obtain ⟨v, hv⟩ : ∃ v, eval v (F * X 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hF (X_ne_zero 0) (MvPolynomial.funext fun x => by rw [h x, map_zero])
  rw [map_mul, eval_X] at hv
  have hv0 := right_ne_zero_of_mul hv
  refine ⟨fun i => v i.succ / v 0, fun h0 => left_ne_zero_of_mul hv ?_⟩
  have hcons : ∀ i, (Fin.cons 1 (fun i : Fin n => v i.succ / v 0) : Fin (n + 1) → k) i =
      (v 0)⁻¹ * v i := by
    refine Fin.cases ?_ fun i => ?_
    · simp [hv0]
    · rw [Fin.cons_succ, div_eq_inv_mul]
  rw [heval]
  have hs : ∑ d ∈ f.support with ∑ i, d i = e, f.coeff d *
        ∏ i, (Fin.cons 1 (fun i : Fin n => v i.succ / v 0) : Fin (n + 1) → k) i ^ d i =
      (v 0)⁻¹ ^ e * ∑ d ∈ f.support with ∑ i, d i = e, f.coeff d * ∏ i, v i ^ d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [hcons, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hd).2]
    ring
  rw [hs] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (inv_ne_zero hv0))

 

@[book "lem:nlst-monic"]
theorem nlst_monic (f : MvPolynomial (Fin (n + 1)) k) (hf : f ≠ 0) :
    (Infinite k → ∃ (c : Fin n → k) (u : k), u ≠ 0 ∧
      (finSuccEquiv k n (aeval (Fin.cons (X 0) fun i => X i.succ + C (c i) * X 0) f)).natDegree =
        f.totalDegree ∧
      (finSuccEquiv k n (aeval (Fin.cons (X 0) fun i => X i.succ + C (c i) * X 0) f)).leadingCoeff =
        C u) ∧
      ∀ r : ℕ, (∀ i, f.degreeOf i < r) → ∃ u : k, u ≠ 0 ∧
        (finSuccEquiv k n
          (aeval (Fin.cons (X 0) fun i => X i.succ + X 0 ^ r ^ (i + 1 : ℕ)) f)).leadingCoeff =
          C u := by
  classical
  constructor
  · intro _
    obtain ⟨c, hc⟩ := nlst_point k n f hf
    refine ⟨c, _, hc, ?_⟩
    let g : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
      Fin.cons Polynomial.X fun i =>
        Polynomial.C (X i) + Polynomial.C (C (c i)) * Polynomial.X
    have hg : ∀ i, finSuccEquiv k n
        ((Fin.cons (X 0) fun i => X i.succ + C (c i) * X 0 :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) i) = g i := by
      refine Fin.cases ?_ fun i => ?_
      · simp only [Fin.cons_zero, finSuccEquiv_X_zero, g]
      · simp only [Fin.cons_succ, map_add, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ, g]
        congr 2
        exact (finSuccEquiv k n).commutes (c i)
    have hdeg : ∀ i, (g i).natDegree ≤ 1 := by
      refine Fin.cases ?_ fun i => ?_
      · simp only [g, Fin.cons_zero]
        exact Polynomial.natDegree_X_le
      · simp only [g, Fin.cons_succ]
        rw [add_comm]
        exact Polynomial.natDegree_linear_le
    have hco : ∀ i, (g i).coeff 1 = C ((Fin.cons 1 c : Fin (n + 1) → k) i) := by
      refine Fin.cases ?_ fun i => ?_
      · simp [g]
      · simp [g, Polynomial.coeff_C]
    rw [nlst_subst]
    simp only [hg]
    have hle : ∀ d ∈ f.support, ∑ i, d i ≤ f.totalDegree := fun d hd => by
      have := le_totalDegree hd
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    set Φ := ∑ d ∈ f.support, Polynomial.C (C (f.coeff d)) * ∏ i, g i ^ d i with hΦ
    have h1 : Φ.natDegree ≤ f.totalDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
        (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (nlst_prod_linear n g hdeg d Finset.univ).1.trans (hle d hd)
    have h2 : Φ.coeff f.totalDegree =
        C (∑ d ∈ f.support with ∑ i, d i = f.totalDegree,
          f.coeff d * ∏ i, (Fin.cons 1 c : Fin (n + 1) → k) i ^ d i) := by
      rw [hΦ, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨h3, h4⟩ := nlst_prod_linear n g hdeg d Finset.univ
      rw [Polynomial.coeff_C_mul]
      split_ifs with h
      · rw [← h, h4]
        simp only [hco, map_mul, map_prod, map_pow]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (h3.trans_lt (lt_of_le_of_ne (hle d hd) h)), mul_zero]
    have h3 : Φ.natDegree = f.totalDegree := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 ?_
      rw [h2]
      exact (map_ne_zero_iff _ (C_injective _ _)).mpr hc
    exact ⟨h3, by rw [Polynomial.leadingCoeff, h3, h2]⟩
  · intro r hr
    have hr0 : 0 < r := (Nat.zero_le _).trans_lt (hr 0)
    let g : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
      Fin.cons Polynomial.X fun i =>
        Polynomial.X ^ r ^ (i + 1 : ℕ) + Polynomial.C (X i)
    have hg : ∀ i, finSuccEquiv k n
        ((Fin.cons (X 0) fun i => X i.succ + X 0 ^ r ^ (i + 1 : ℕ) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) i) = g i := by
      refine Fin.cases ?_ fun i => ?_
      · simp only [Fin.cons_zero, finSuccEquiv_X_zero, g]
      · simp only [Fin.cons_succ, map_add, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, g]
        rw [add_comm]
    have hmon : ∀ i, (g i).Monic ∧ (g i).natDegree = r ^ (i : ℕ) := by
      refine Fin.cases ?_ fun i => ?_
      · simp only [g, Fin.cons_zero]
        exact ⟨Polynomial.monic_X, by simp⟩
      · simp only [g, Fin.cons_succ]
        have : r ^ (i + 1 : ℕ) ≠ 0 := pow_ne_zero _ hr0.ne'
        exact ⟨Polynomial.monic_X_pow_add_C _ this, by simp⟩
    let M : (Fin (n + 1) →₀ ℕ) → Polynomial (MvPolynomial (Fin n) k) := fun d => ∏ i, g i ^ d i
    have hM : ∀ d, (M d).Monic := fun d =>
      Polynomial.monic_prod_of_monic _ _ fun i _ => (hmon i).1.pow _
    have hMd : ∀ d, (M d).natDegree = ∑ i, d i * r ^ (i : ℕ) := fun d => by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (hmon i).1.pow _]
      exact Finset.sum_congr rfl fun i _ => by rw [(hmon i).1.natDegree_pow, (hmon i).2]
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image f.support (fun d => (M d).natDegree)
      (support_nonempty.mpr hf)
    have hlt : ∀ d ∈ f.support, ∀ i, d i < r := fun d hd i =>
      (monomial_le_degreeOf i hd).trans_lt (hr i)
    refine ⟨f.coeff a, mem_support_iff.mp ha, ?_⟩
    rw [nlst_subst]
    simp only [hg]
    refine nlst_leadingCoeff_sum f.support (fun d => C (f.coeff d)) M a ha
      ((map_ne_zero_iff _ (C_injective _ _)).mpr (mem_support_iff.mp ha)) (fun d _ => hM d)
      fun d hd hne => lt_of_le_of_ne (hmax d hd) fun h => hne ?_
    rw [hMd, hMd] at h
    exact DFunLike.coe_injective (nlst_digits r (n + 1) d a (hlt d hd) (hlt a ha) h)

end Monic

section Normalization

 

private theorem nlst_integral_of_comp {R : Type*} {S : Type*} {A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra S A] (f : R →+* A) (g : R →+* S) (h : (algebraMap S A).comp g = f) (x : A)
    (hx : f.IsIntegralElem x) : IsIntegral S x := by
  obtain ⟨p, hp, h0⟩ := hx
  exact ⟨p.map g, hp.map g, by rw [Polynomial.eval₂_map, h, h0]⟩

 
private theorem nlst_eval_cons {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {n : ℕ} (t : A) (b : Fin n → A) (f : MvPolynomial (Fin (n + 1)) k) :
    aeval (Fin.cons t b : Fin (n + 1) → A) f =
      Polynomial.eval₂ (aeval b : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom t
        (finSuccEquiv k n f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : finSuccEquiv k n (C c) = Polynomial.C (C c) := (finSuccEquiv k n).commutes c
    rw [this, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finSuccEquiv_X_zero, Polynomial.eval₂_X, Fin.cons_zero]
    · rw [finSuccEquiv_X_succ, Polynomial.eval₂_C, Fin.cons_succ]
      simp

 
private theorem nlst_normal_aux (k : Type u) [Field k] [Infinite k] (A : Type v) [CommRing A]
    [Algebra k A] [Nontrivial A] : ∀ (n : ℕ) (a : Fin n → A),
    ∃ d ≤ n, ∃ y : Fin d → A, (∀ j, y j ∈ Submodule.span k (Set.range a)) ∧
      AlgebraicIndependent k y ∧ ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (a i)
  | 0, a => ⟨0, le_rfl, a, fun j => j.elim0,
      algebraicIndependent_empty_type_iff.mpr (algebraMap k A).injective, fun i => i.elim0⟩
  | n + 1, a => by
    by_cases ha : AlgebraicIndependent k a
    · exact ⟨n + 1, le_rfl, a, fun j => Submodule.subset_span ⟨j, rfl⟩, ha, fun i =>
        isIntegral_algebraMap (R := Algebra.adjoin k (Set.range a))
          (x := ⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)⟩
    rw [algebraicIndependent_iff] at ha
    push Not at ha
    obtain ⟨f, hf0, hf⟩ := ha
    obtain ⟨c, u, hu, -, hlead⟩ := (nlst_monic k n f hf).1 inferInstance
    let b : Fin n → A := fun i => a i.succ - c i • a 0
    obtain ⟨d, hd, y, hy, hind, hint⟩ := nlst_normal_aux k A n b
    let R := Algebra.adjoin k (Set.range y)
    let p := finSuccEquiv k n (aeval (Fin.cons (X 0) fun i => X i.succ + C (c i) * X 0) f)
    have hp : Polynomial.eval₂ (aeval b : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom
        (a 0) p = 0 := by
      rw [← nlst_eval_cons, ← AlgHom.comp_apply, comp_aeval, ← hf0]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [b, Algebra.smul_def]
    have h1 : (aeval b : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom.IsIntegralElem (a 0) := by
      refine ⟨Polynomial.C (C u⁻¹) * p, ?_, by rw [Polynomial.eval₂_mul, hp, mul_zero]⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead,
        ← C_mul, inv_mul_cancel₀ hu, C_1]
    have h2 : IsIntegral R (a 0) := by
      let g : MvPolynomial (Fin n) k →ₐ[k] integralClosure R A := aeval fun i => ⟨b i, hint i⟩
      have h3 : IsIntegral (integralClosure R A) (a 0) := by
        refine nlst_integral_of_comp _ g.toRingHom ?_ _ h1
        refine MvPolynomial.ringHom_ext (fun x => ?_) fun i => ?_
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHom_C]
          rfl
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g, aeval_X]
          rfl
      exact isIntegral_trans (R := R) (a 0) h3
    refine ⟨d, hd.trans n.le_succ, y, fun j => ?_, hind, Fin.cases h2 fun i => ?_⟩
    · refine Submodule.span_le.mpr ?_ (hy j)
      rintro _ ⟨i, rfl⟩
      exact sub_mem (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · have h3 : a i.succ = b i + algebraMap R A (algebraMap k R (c i)) * a 0 := by
        rw [← IsScalarTower.algebraMap_apply k R A, ← Algebra.smul_def]
        simp [b]
      rw [h3]
      exact (hint i).add (isIntegral_algebraMap.mul h2)

 
private theorem nlst_finite_adjoin (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {n d : ℕ} (a : Fin n → A) (ha : Algebra.adjoin k (Set.range a) = ⊤) (y : Fin d → A)
    (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (a i)) :
    IntxFiniteAlgebra (Algebra.adjoin k (Set.range y)) A := by
  have hft : Algebra.FiniteType k A := (nlst_affine_iff k A).mpr ⟨n, a, ha⟩
  have h1 : Algebra.FiniteType (Algebra.adjoin k (Set.range y)) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  have h2 : Algebra.IsIntegral (Algebra.adjoin k (Set.range y)) A := by
    refine ⟨fun x => ?_⟩
    have hle : Algebra.adjoin k (Set.range a) ≤
        (integralClosure (Algebra.adjoin k (Set.range y)) A).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact h i
    exact hle (ha ▸ Algebra.mem_top)
  exact Algebra.IsIntegral.finite

 

@[book "thm:nlst-noether-normalization"]
theorem nlst_noether_normalization (k : Type u) [Field k] [Infinite k] (A : Type v) [CommRing A]
    [Algebra k A] [Nontrivial A] (n : ℕ) (a : Fin n → A)
    (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    ∃ d ≤ n, ∃ y : Fin d → A, (∀ j, y j ∈ Submodule.span k (Set.range a)) ∧
      AlgebraicIndependent k y ∧ IntxFiniteAlgebra (Algebra.adjoin k (Set.range y)) A := by
  obtain ⟨d, hd, y, hy, hind, hint⟩ := nlst_normal_aux k A n a
  exact ⟨d, hd, y, hy, hind, nlst_finite_adjoin k a ha y hint⟩

 

@[book "prop:nlst-finite-field-normalization"]
theorem nlst_finite_field_normalization (k : Type u) [Field k] (A : Type v) [CommRing A]
    [Algebra k A] [Nontrivial A] (n : ℕ) (a : Fin n → A)
    (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    ∃ d ≤ n, ∃ y : Fin d → A,
      AlgebraicIndependent k y ∧ IntxFiniteAlgebra (Algebra.adjoin k (Set.range y)) A := by
  let φ : MvPolynomial (Fin n) k →ₐ[k] A := aeval a
  have hφ : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← ha, Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨d, hd, g, hg, hgi⟩ := exists_integral_inj_algHom_of_quotient (RingHom.ker φ)
    (RingHom.ker_ne_top φ)
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let G : MvPolynomial (Fin d) k →ₐ[k] A := e.toAlgHom.comp g
  have hG : aeval (fun j => G (X j)) = G := MvPolynomial.algHom_ext fun j => by rw [aeval_X]
  have hinj : Function.Injective G := e.injective.comp hg
  have hint : G.toRingHom.IsIntegral :=
    hgi.trans _ _ (RingHom.isIntegral_of_surjective _ e.surjective)
  refine ⟨d, hd, fun j => G (X j), ?_, nlst_finite_adjoin k a ha _ fun i => ?_⟩
  · rw [algebraicIndependent_iff_injective_aeval, hG]
    exact hinj
  · refine nlst_integral_of_comp G.toRingHom
      (aeval (fun j => ⟨G (X j), Algebra.subset_adjoin ⟨j, rfl⟩⟩) :
        MvPolynomial (Fin d) k →ₐ[k] Algebra.adjoin k (Set.range fun j => G (X j))).toRingHom
      ?_ _ (hint _)
    refine MvPolynomial.ringHom_ext (fun x => ?_) fun j => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHom_C]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl

 

@[book "prop:nlst-projection"]
theorem nlst_projection (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) (V : Set (Fin n → k))
    (hV : NlstVariety V) (hne : V.Nonempty) :
    ∃ (d : ℕ) (l : Fin d → (Fin n → k) →ₗ[k] k), ∀ b : Fin d → k,
      {a ∈ V | (fun j => l j a) = b}.Nonempty ∧ {a ∈ V | (fun j => l j a) = b}.Finite := by
  classical
  have hne' : vanishingIdeal k V ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hne
    intro htop
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ vanishingIdeal k V := htop ▸ Submodule.mem_top
    have := h1 a ha
    simp at this
  have : Nontrivial (nlstCoordinateRing V) := Ideal.Quotient.nontrivial_iff.mpr hne'
  have : Infinite k := IsAlgClosed.instInfinite
  let q : MvPolynomial (Fin n) k →ₐ[k] nlstCoordinateRing V := Ideal.Quotient.mkₐ k _
  let x : Fin n → nlstCoordinateRing V := fun i => q (X i)
  have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
    have h1 : aeval x = q := MvPolynomial.algHom_ext fun i => by rw [aeval_X]
    rw [Algebra.adjoin_range_eq_range_aeval, h1, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k _
  obtain ⟨d, -, y, hy, hind, hfin⟩ := nlst_noether_normalization k _ n x hx
  let R := Algebra.adjoin k (Set.range y)
  have hint : Algebra.IsIntegral R (nlstCoordinateRing V) := Algebra.IsIntegral.of_finite R _
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).mp (hy j)
  let l : Fin d → (Fin n → k) →ₗ[k] k := fun j => ∑ i, c j i • LinearMap.proj i
  have hl : ∀ (θ : nlstCoordinateRing V →ₐ[k] k) (j : Fin d),
      θ (y j) = l j fun i => θ (x i) := by
    intro θ j
    rw [← hc j, map_sum]
    simp [l]
  refine ⟨d, l, fun b => ?_⟩
  let β : R →ₐ[k] k := (aeval b).comp hind.aevalEquiv.symm.toAlgHom
  have hβ : ∀ j (h : y j ∈ R), β ⟨y j, h⟩ = b j := by
    intro j h
    have h1 : hind.aevalEquiv (X j) = ⟨y j, h⟩ := by
      apply Subtype.val_injective
      change algebraMap R _ (hind.aevalEquiv (X j)) = y j
      rw [hind.algebraMap_aevalEquiv, aeval_X]
    change aeval b (hind.aevalEquiv.symm ⟨y j, h⟩) = b j
    rw [← h1, AlgEquiv.symm_apply_apply, aeval_X]
  constructor
  · have hmax : (RingHom.ker β).IsMaximal := RingHom.ker_isMaximal_of_surjective β fun z =>
      ⟨algebraMap k R z, β.commutes z⟩
    obtain ⟨m, hm, hmβ⟩ := intx_lying_over R (nlstCoordinateRing V) (RingHom.ker β) hmax.isPrime
    have hm' : m.IsMaximal := by
      have : (m.under R).IsMaximal := hmβ ▸ hmax
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) m this
    have hbij := (nlst_residue_fields.{u, u, u} k (nlstCoordinateRing V) m).1.2 inferInstance
    let e : k ≃ₐ[k] nlstCoordinateRing V ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
    let θ : nlstCoordinateRing V →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
    have hθ : ∀ z ∈ m, θ z = 0 := by
      intro z hz
      change e.symm (Ideal.Quotient.mk m z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
    refine ⟨fun i => θ (x i), ?_, ?_⟩
    · refine (nlst_variety_eq hV).subset ?_
      intro f hf
      have h1 : aeval (fun i => θ (x i)) = θ.comp q :=
        MvPolynomial.algHom_ext fun i => by rw [aeval_X]; rfl
      rw [h1]
      change θ (Ideal.Quotient.mk _ f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    · funext j
      rw [← hl]
      have hyj : y j ∈ R := Algebra.subset_adjoin ⟨j, rfl⟩
      have h1 : (⟨y j, hyj⟩ - algebraMap k R (b j) : R) ∈ m.under R := by
        rw [hmβ, RingHom.mem_ker, map_sub, hβ, β.commutes]
        simp
      have h2 := hθ _ h1
      rw [map_sub] at h2
      change θ (y j - algebraMap k _ (b j)) = 0 at h2
      rw [map_sub, θ.commutes, sub_eq_zero] at h2
      exact h2
  · choose F hF hF0 using fun i => hint.isIntegral (x i)
    refine Set.Finite.subset (Set.Finite.pi fun i =>
      ((F i).map (β : R →+* k)).roots.toFinset.finite_toSet) fun a ha => ?_
    obtain ⟨ha, hab⟩ := ha
    let θ : nlstCoordinateRing V →ₐ[k] k := Ideal.Quotient.liftₐ _ (aeval a) fun f hf => hf a ha
    have hθx : ∀ i, θ (x i) = a i := fun i => by
      change aeval a (X i) = a i
      rw [aeval_X]
    have hθ : (θ : nlstCoordinateRing V →+* k).comp (algebraMap R (nlstCoordinateRing V)) = β := by
      have h1 : (θ.comp (R.val)) = β := by
        have h2 : (θ.comp R.val).comp hind.aevalEquiv.toAlgHom =
            β.comp hind.aevalEquiv.toAlgHom := by
          refine MvPolynomial.algHom_ext fun j => ?_
          have hyj : y j ∈ R := Algebra.subset_adjoin ⟨j, rfl⟩
          have h3 : hind.aevalEquiv (X j) = ⟨y j, hyj⟩ := by
            apply Subtype.val_injective
            change algebraMap R _ (hind.aevalEquiv (X j)) = y j
            rw [hind.algebraMap_aevalEquiv, aeval_X]
          change θ (R.val (hind.aevalEquiv (X j))) = β (hind.aevalEquiv (X j))
          rw [h3, hβ]
          change θ (y j) = b j
          rw [hl]
          simp only [hθx]
          exact congrFun hab j
        refine AlgHom.ext fun z => ?_
        obtain ⟨z, rfl⟩ := hind.aevalEquiv.surjective z
        exact DFunLike.congr_fun h2 z
      exact congrArg (fun g : R →ₐ[k] k => (g : R →+* k)) h1
    intro i _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ((hF i).map _).ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_map, ← hθ, ← hθx i]
    have h1 := Polynomial.hom_eval₂ (F i) (algebraMap R (nlstCoordinateRing V))
      (θ : nlstCoordinateRing V →+* k) (x i)
    rw [hF0, map_zero] at h1
    exact h1.symm

end Normalization

 

section Dimension

 
private theorem nlst_height_maximal (k : Type u) [Field k] :
    ∀ (n : ℕ) (m : Ideal (MvPolynomial (Fin n) k)) [m.IsMaximal], m.height = n
  | 0, m, hm => by
    have h1 := Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h1
    have h2 : m.height ≤ (0 : ℕ) := by exact_mod_cast h1
    simpa using h2
  | n + 1, m, hm => by
    let e := (finSuccEquiv k n).toRingEquiv
    let m' : Ideal (Polynomial (MvPolynomial (Fin n) k)) := m.comap e.symm
    have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
    have h1 : m'.height = m.height := RingEquiv.height_comap e.symm m
    have hp : (m'.under (MvPolynomial (Fin n) k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing m'
    rw [← h1, Polynomial.height_eq_height_add_one (m'.under (MvPolynomial (Fin n) k)) m',
      nlst_height_maximal k n _]
    push_cast
    rfl

variable (k : Type u) [Field k]

private theorem nlst_dim_polynomial (n : ℕ) : prspDim (MvPolynomial (Fin n) k) = n := by
  rw [prspDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

 

private theorem nlst_normal_dim (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] :
    ∃ (d : ℕ) (_ : Algebra (MvPolynomial (Fin d) k) A),
      IsScalarTower k (MvPolynomial (Fin d) k) A ∧ FaithfulSMul (MvPolynomial (Fin d) k) A ∧
      Algebra.IsIntegral (MvPolynomial (Fin d) k) A ∧ prspDim A = d ∧ Algebra.trdeg k A = d := by
  obtain ⟨d, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin d) k) A := g.toRingHom.toAlgebra
  have h1 : IsScalarTower k (MvPolynomial (Fin d) k) A :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have h2 : FaithfulSMul (MvPolynomial (Fin d) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have h3 : Algebra.IsIntegral (MvPolynomial (Fin d) k) A := ⟨hi⟩
  refine ⟨d, _, h1, h2, h3, ?_, ?_⟩
  · rw [intx_dimension (MvPolynomial (Fin d) k) A, nlst_dim_polynomial]
  · have h4 := lift_trdeg_add_eq k (MvPolynomial (Fin d) k) A
    have h5 : Algebra.trdeg (MvPolynomial (Fin d) k) A = 0 := trdeg_eq_zero
    rw [h5, MvPolynomial.trdeg_of_isDomain] at h4
    have h6 : Cardinal.lift.{u} (Algebra.trdeg k A) = Cardinal.lift.{u} (d : Cardinal.{v}) := by
      rw [← h4]
      simp
    exact Cardinal.lift_injective h6

 
private theorem nlst_trdeg_fraction (A : Type v) (K : Type v) [CommRing A] [IsDomain A]
    [Algebra k A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K]
    [IsScalarTower k A K] : Algebra.trdeg k K = Algebra.trdeg k A := by
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr (IsFractionRing.injective A K)
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  rw [← trdeg_add_eq k A (A := K), trdeg_eq_zero (R := A) (A := K), add_zero]

 

private theorem nlst_drop_bot (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] (p : PrimeSpectrum A) (hp : ⊥ < p)
    (hmin : ∀ q : PrimeSpectrum A, ⊥ < q → q ≤ p → q = p) :
    prspDim (A ⧸ p.asIdeal) + 1 = prspDim A := by
  obtain ⟨d, _, _, _, _, hd, -⟩ := nlst_normal_dim k A
  let P := MvPolynomial (Fin d) k
  let p₀ : Ideal P := p.asIdeal.under P
  have hbot : (⊥ : Ideal A).under P = ⊥ := by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective P A)
  have hp0 : p₀ ≠ ⊥ := by
    intro h
    have := intx_incomparability P A ⊥ p.asIdeal Ideal.isPrime_bot p.isPrime bot_le
      (by rw [hbot]; exact h.symm)
    exact hp.ne (PrimeSpectrum.ext this)
  have hprime : p₀.IsPrime := inferInstance
  obtain ⟨f, hf, hfp⟩ := hprime.exists_mem_prime_of_ne_bot hp0
  have hfs : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hfp.ne_zero).mpr hfp
  have heq : p₀ = Ideal.span {f} := by
    obtain ⟨q, hq, hqp, hqf⟩ := intx_going_down P A (Ideal.span {f}) p₀ hfs hprime
      ((Ideal.span_singleton_le_iff_mem _).mpr hf) p.asIdeal p.isPrime rfl
    have hq0 : q ≠ ⊥ := by
      rintro rfl
      rw [hbot] at hqf
      exact hfp.ne_zero (Ideal.span_singleton_eq_bot.mp hqf.symm)
    have h1 := hmin ⟨q, hq⟩ (bot_lt_iff_ne_bot.mpr fun h => hq0 (congrArg PrimeSpectrum.asIdeal h))
      hqp
    exact (congrArg (fun r : PrimeSpectrum A => r.asIdeal.under P) h1).symm.trans hqf
  have h1 : prspDim (A ⧸ p.asIdeal) = prspDim (P ⧸ p₀) := by
    have : FaithfulSMul (P ⧸ p₀) (A ⧸ p.asIdeal) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective
    exact intx_dimension (P ⧸ p₀) (A ⧸ p.asIdeal)
  apply le_antisymm
  · refine le_trans ?_ (prsp_height_add_dim_le p)
    rw [add_comm]
    refine add_le_add_left ?_ _
    have h2 : (1 : ℕ∞) ≤ prspHeight p := by
      rw [Order.one_le_iff_ne_zero, Ne, Order.height_eq_zero]
      exact fun h => hp.not_ge (h bot_le)
    exact_mod_cast h2
  · obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal p₀ hprime.ne_top
    have h2 := Ideal.height_le_ringKrullDim_quotient_add_one (hle hf)
    rw [nlst_height_maximal k d m, ← heq] at h2
    rw [hd, h1]
    exact_mod_cast h2

 
private theorem nlst_drop (A : Type v) [CommRing A] [Algebra k A] [NlstAffineAlgebra k A]
    (p q : PrimeSpectrum A) (h : p ⋖ q) :
    prspDim (A ⧸ q.asIdeal) + 1 = prspDim (A ⧸ p.asIdeal) := by
  let π := Ideal.Quotient.mk p.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = p.asIdeal := Ideal.mk_ker
  have hle : p.asIdeal ≤ q.asIdeal := h.le
  have hq : (q.asIdeal.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (by rw [hker]; exact hle)
  have hco : (q.asIdeal.map π).comap π = q.asIdeal := by
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left]
    exact hle
  have hbot : (⊥ : Ideal (A ⧸ p.asIdeal)).comap π = p.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot, hker]
  have key := nlst_drop_bot k (A ⧸ p.asIdeal) ⟨_, hq⟩ ?_ ?_
  · rw [← key]
    congr 1
    exact (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)).symm
  · rw [bot_lt_iff_ne_bot]
    intro h0
    have h1 : q.asIdeal.map π = ⊥ := congrArg PrimeSpectrum.asIdeal h0
    rw [h1, hbot] at hco
    exact h.lt.ne (PrimeSpectrum.ext hco)
  · intro r hr hrq
    have h1 : p < PrimeSpectrum.comap π r := by
      refine lt_of_le_of_ne ?_ fun h0 => hr.ne ?_
      · change p.asIdeal ≤ r.asIdeal.comap π
        exact hbot.ge.trans (Ideal.comap_mono bot_le)
      · apply PrimeSpectrum.ext
        apply Ideal.comap_injective_of_surjective π hπ
        exact hbot.trans (congrArg PrimeSpectrum.asIdeal h0)
    have h2 : PrimeSpectrum.comap π r ≤ q := by
      change r.asIdeal.comap π ≤ q.asIdeal
      rw [← hco]
      exact Ideal.comap_mono hrq
    have h3 := h2.eq_of_not_lt (h.2 h1)
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective π hπ
    exact (congrArg PrimeSpectrum.asIdeal h3).trans hco.symm

end Dimension

 
def NlstSaturated {A : Type v} [CommRing A] (c : PrspChain A) : Prop :=
  ∀ i : Fin c.length, c i.castSucc ⋖ c i.succ

section DimensionTheorems

variable (k : Type u) [Field k]

 
private theorem nlst_chain (A : Type v) [CommRing A] [Algebra k A] [NlstAffineAlgebra k A]
    (c : PrspChain A) (hc : NlstSaturated c) :
    prspDim (A ⧸ c.last.asIdeal) + (c.length : WithBot ℕ∞) = prspDim (A ⧸ c.head.asIdeal) := by
  have key : ∀ (i : ℕ) (hi : i < c.length + 1),
      prspDim (A ⧸ (c ⟨i, hi⟩).asIdeal) + (i : WithBot ℕ∞) = prspDim (A ⧸ c.head.asIdeal) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [Nat.cast_zero, add_zero]
      rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega), Nat.cast_succ, add_comm (i : WithBot ℕ∞) 1, ← add_assoc]
      congr 1
      exact nlst_drop k A _ _ (hc ⟨i, by omega⟩)
  exact key c.length (Nat.lt_succ_self _)

 

private theorem nlst_height_add (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] (p : PrimeSpectrum A) :
    (prspHeight p : WithBot ℕ∞) + prspDim (A ⧸ p.asIdeal) = prspDim A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨h, hh⟩ : ∃ h : ℕ, prspHeight p = h := by
    have : p.asIdeal.height ≠ ⊤ := Ideal.height_ne_top p.isPrime.ne_top
    rw [← (prsp_height_eq p).2] at this
    exact ⟨_, (ENat.natCast_toNat this).symm⟩
  obtain ⟨c, hlast, hlen⟩ := Order.exists_series_of_height_eq_coe p hh
  have hidx : ∀ i : Fin (c.length + 1), Order.height (c i) = (i : ℕ) :=
    Order.height_eq_index_of_length_eq_height_last (by rw [hlast, hlen]; exact hh.symm)
  have hsat : NlstSaturated c := by
    intro i
    refine ⟨c.step i, fun r h1 h2 => ?_⟩
    have h3 := Order.height_add_one_le h1
    have h4 := Order.height_add_one_le h2
    rw [hidx] at h3 h4
    have h5 : ((i : ℕ) + 1 + 1 : ℕ∞) ≤ ((i : ℕ) + 1 : ℕ) :=
      (add_le_add_left (by exact_mod_cast h3) 1).trans (by exact_mod_cast h4)
    have h6 : (i : ℕ) + 1 + 1 ≤ (i : ℕ) + 1 := by exact_mod_cast h5
    omega
  have hhead : c.head = ⊥ := by
    have h1 : Order.height (c 0) = 0 := by simpa using hidx 0
    exact le_bot_iff.mp ((Order.height_eq_zero.mp h1) bot_le)
  have h1 := nlst_chain k A c hsat
  rw [hlast, hlen, hhead] at h1
  rw [hh, add_comm]
  refine h1.trans ?_
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)

 

@[book "lem:nlst-dimension-drop"]
theorem nlst_dimension_drop (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] (p : PrimeSpectrum A) (hp : p.asIdeal ≠ ⊥) :
    Algebra.trdeg k (FractionRing (A ⧸ p.asIdeal)) < Algebra.trdeg k (FractionRing A) := by
  obtain ⟨d, _, _, _, _, hd, ht⟩ := nlst_normal_dim k A
  obtain ⟨d', _, _, _, _, hd', ht'⟩ := nlst_normal_dim k (A ⧸ p.asIdeal)
  rw [nlst_trdeg_fraction k A (FractionRing A),
    nlst_trdeg_fraction k (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)), ht, ht', Nat.cast_lt]
  have h1 := nlst_height_add k A p
  rw [hd, hd'] at h1
  have h2 : (1 : ℕ∞) ≤ prspHeight p := by
    rw [Order.one_le_iff_ne_zero, Ne, Order.height_eq_zero]
    exact fun h => hp (le_bot_iff.mp (h (bot_le : (⊥ : PrimeSpectrum A) ≤ p)))
  have h3 : (1 : WithBot ℕ∞) + (d' : WithBot ℕ∞) ≤ d := by
    rw [← h1]
    exact add_le_add_left (by exact_mod_cast h2) _
  have h4 : 1 + d' ≤ d := by exact_mod_cast h3
  omega

 

@[book "lem:nlst-height-one"]
theorem nlst_height_one (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] (p : PrimeSpectrum A) (hp : prspHeight p = 1) :
    Algebra.trdeg k (FractionRing (A ⧸ p.asIdeal)) + 1 = Algebra.trdeg k (FractionRing A) := by
  obtain ⟨d, _, _, _, _, hd, ht⟩ := nlst_normal_dim k A
  obtain ⟨d', _, _, _, _, hd', ht'⟩ := nlst_normal_dim k (A ⧸ p.asIdeal)
  rw [nlst_trdeg_fraction k A (FractionRing A),
    nlst_trdeg_fraction k (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)), ht, ht']
  have h1 := nlst_height_add k A p
  rw [hd, hd', hp] at h1
  have h2 : 1 + d' = d := by exact_mod_cast h1
  rw [← h2, add_comm]
  push_cast
  rfl

 

@[book "thm:nlst-dimension"]
theorem nlst_dimension (A : Type v) (K : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K]
    [IsScalarTower k A K] :
    ∃ d : ℕ, prspDim A = d ∧ Algebra.trdeg k K = d ∧
      ∀ c : PrspChain A, NlstSaturated c → IsMin c.head → IsMax c.last → c.length = d := by
  obtain ⟨d, _, _, _, _, hd, ht⟩ := nlst_normal_dim k A
  refine ⟨d, hd, by rw [nlst_trdeg_fraction k A, ht], fun c hc hmin hmax => ?_⟩
  have h1 := nlst_chain k A c hc
  have h2 : c.head = ⊥ := le_bot_iff.mp (hmin bot_le)
  have h3 : c.last.asIdeal.IsMaximal := by
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ c.last.isPrime.ne_top
    have h4 : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ≤ c.last := hmax hle
    exact le_antisymm hle h4 ▸ hm
  let := Ideal.Quotient.field c.last.asIdeal
  rw [prspDim, ringKrullDim_eq_zero_of_field, zero_add, h2] at h1
  have h4 : prspDim (A ⧸ (⊥ : PrimeSpectrum A).asIdeal) = prspDim A :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
  rw [h4, hd] at h1
  exact_mod_cast h1

 

@[book "cor:nlst-polynomial-dimension"]
theorem nlst_polynomial_dimension (n : ℕ) :
    (prspDim (MvPolynomial (Fin n) k) = n ∧
      ∀ m : PrimeSpectrum (MvPolynomial (Fin n) k), m.asIdeal.IsMaximal → prspHeight m = n) ∧
      ((∀ p : PrimeSpectrum (MvPolynomial (Fin n) k),
        prspHeight p = 1 ↔ ∃ f, Irreducible f ∧ p.asIdeal = Ideal.span {f}) ∧
        ∀ f : MvPolynomial (Fin n) k, Irreducible f →
          prspDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) + 1 = n) ∧
      (∀ (A : Type v) [CommRing A] (d : ℕ) [Algebra (MvPolynomial (Fin d) k) A]
        [FaithfulSMul (MvPolynomial (Fin d) k) A] [IntxFiniteAlgebra (MvPolynomial (Fin d) k) A],
        prspDim A = d) ∧
      ∀ (A : Type v) [CommRing A] [Algebra k A] (a : Fin n → A),
        Algebra.adjoin k (Set.range a) = ⊤ → prspDim A ≤ n := by
  have hht : ∀ p : PrimeSpectrum (MvPolynomial (Fin n) k),
      prspHeight p = 1 ↔ ∃ f, Irreducible f ∧ p.asIdeal = Ideal.span {f} := by
    intro p
    rw [(prsp_height_eq p).2]
    constructor
    · intro h
      have h0 : p.asIdeal ≠ ⊥ := p.asIdeal.ne_bot_of_height_eq_one h
      obtain ⟨f, hf, hfp⟩ := p.isPrime.exists_mem_prime_of_ne_bot h0
      exact ⟨f, hfp.irreducible, p.asIdeal.eq_span_singleton_of_height_eq_one h hf hfp⟩
    · rintro ⟨f, hf, hp⟩
      have h1 : (p.asIdeal).IsPrincipal := ⟨f, hp⟩
      apply le_antisymm
      · refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes p.asIdeal p.asIdeal ?_
        rw [Ideal.minimalPrimes_eq_subsingleton_self]
        rfl
      · rw [Order.one_le_iff_ne_zero, ← (prsp_height_eq p).2, Ne, Order.height_eq_zero]
        intro h
        have h2 : p.asIdeal = ⊥ := le_bot_iff.mp (h (bot_le : (⊥ : PrimeSpectrum _) ≤ p))
        rw [hp, Ideal.span_singleton_eq_bot] at h2
        exact hf.ne_zero h2
  refine ⟨⟨nlst_dim_polynomial k n, fun m hm => ?_⟩, ⟨hht, fun f hf => ?_⟩, fun A _ d _ _ _ => ?_,
    fun A _ _ a ha => ?_⟩
  · rw [(prsp_height_eq m).2]
    exact nlst_height_maximal k n m.asIdeal
  · have hp : (Ideal.span {f}).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)
    have h1 := nlst_height_add k (MvPolynomial (Fin n) k) ⟨_, hp⟩
    rw [(hht ⟨_, hp⟩).mpr ⟨f, hf, rfl⟩, nlst_dim_polynomial, add_comm] at h1
    exact h1
  · have : Algebra.IsIntegral (MvPolynomial (Fin d) k) A := Algebra.IsIntegral.of_finite _ A
    rw [intx_dimension (MvPolynomial (Fin d) k) A, nlst_dim_polynomial]
  · rw [← nlst_dim_polynomial k n]
    refine ringKrullDim_le_of_surjective (aeval a : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom ?_
    change Function.Surjective (aeval a : MvPolynomial (Fin n) k →ₐ[k] A)
    rw [← AlgHom.range_eq_top, ← ha, Algebra.adjoin_range_eq_range_aeval]

 

@[book "prop:nlst-catenary"]
theorem nlst_catenary (A : Type v) [CommRing A] [IsDomain A] [Algebra k A]
    [NlstAffineAlgebra k A] :
    (∀ p : PrimeSpectrum A,
      (prspHeight p : WithBot ℕ∞) + prspDim (A ⧸ p.asIdeal) = prspDim A) ∧
      ∀ (p q : PrimeSpectrum A) (c : PrspChain A), c.head = p → c.last = q → NlstSaturated c →
        prspDim (A ⧸ q.asIdeal) + (c.length : WithBot ℕ∞) = prspDim (A ⧸ p.asIdeal) := by
  refine ⟨nlst_height_add k A, ?_⟩
  rintro _ _ c rfl rfl hc
  exact nlst_chain k A c hc

end DimensionTheorems

 

 

@[book "def:nlst-jacobson"]
abbrev NlstJacobson (A : Type u) [CommRing A] : Prop := IsJacobsonRing A

 

theorem nlst_jacobson_iff (A : Type u) [CommRing A] :
    NlstJacobson A ↔
      ∀ p : Ideal A, p.IsPrime → ∃ S : Set (Ideal A), (∀ m ∈ S, m.IsMaximal) ∧ p = sInf S := by
  constructor
  · intro h p hp
    exact ⟨{m | p ≤ m ∧ m.IsMaximal}, fun m hm => hm.2, (h.out hp.isRadical).symm⟩
  · intro h
    rw [NlstJacobson, isJacobsonRing_iff_sInf_maximal]
    intro p hp
    obtain ⟨S, hS, hp⟩ := h p hp
    exact ⟨S, fun m hm => Or.inl (hS m hm), hp⟩

 

@[book "lem:nlst-jacobson"]
theorem nlst_jacobson_field (A : Type u) (B : Type v) [CommRing A] [CommRing B] [IsDomain A]
    [IsDomain B] [Algebra A B] [FaithfulSMul A B] [NlstJacobson A] [Algebra.FiniteType A B] (b : B)
    (hb : b ≠ 0) (h : IsField (Localization.Away b)) :
    IsField A ∧ IsField B ∧ Module.Finite A B := by
  let := h.toField
  have h1 : Algebra.FiniteType B (Localization.Away b) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers b) _
  have h2 : Algebra.FiniteType A (Localization.Away b) :=
    Algebra.FiniteType.trans (S := B) ‹_› h1
  have h3 : Module.Finite A (Localization.Away b) := finite_of_finite_type_of_isJacobsonRing A _
  have hinj : Function.Injective (algebraMap B (Localization.Away b)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  have h4 : Algebra.IsIntegral A (Localization.Away b) := Algebra.IsIntegral.of_finite A _
  have h5 : Algebra.IsIntegral A B := ⟨fun x => (isIntegral_algHom_iff
    (IsScalarTower.toAlgHom A B (Localization.Away b)) hinj).mp (h4.isIntegral _)⟩
  have hA : IsField A := by
    refine isField_of_isIntegral_of_isField (S := Localization.Away b) ?_ h
    rw [IsScalarTower.algebraMap_eq A B (Localization.Away b)]
    exact hinj.comp (FaithfulSMul.algebraMap_injective A B)
  exact ⟨hA, isField_of_isIntegral_of_isField' hA, Algebra.IsIntegral.finite⟩

 
private theorem nlst_jacobson_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.jacobson_bot] at hx
    have h1 := Ring.mem_jacobson_iff.mp hx x
    rw [Int.isUnit_iff] at h1
    have h2 : x * x = 0 := by
      rcases h1 with h1 | h1
      · linarith
      · nlinarith [mul_self_nonneg x]
    exact mul_self_eq_zero.mp h2
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

 

@[book "prop:nlst-jacobson"]
theorem nlst_jacobson (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [NlstJacobson A] [Algebra.FiniteType A B] :
    (NlstJacobson B ∧ ∀ (n : Ideal B) [n.IsMaximal],
      (n.under A).IsMaximal ∧ Module.Finite (A ⧸ n.under A) (B ⧸ n)) ∧
      (∀ (k : Type w) (C : Type v) [Field k] [CommRing C] [Algebra k C] [NlstAffineAlgebra k C],
        NlstJacobson C) ∧
      ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)),
        NlstJacobson (MvPolynomial (Fin n) ℤ ⧸ I) := by
  refine ⟨⟨isJacobsonRing_of_finiteType (A := A), fun n _ => ?_⟩, fun k C _ _ _ _ =>
    isJacobsonRing_of_finiteType (A := k), fun n I => ?_⟩
  · let := Ideal.Quotient.field n
    have h1 : Module.Finite A (B ⧸ n) := finite_of_finite_type_of_isJacobsonRing A (B ⧸ n)
    have h2 : (algebraMap A (B ⧸ n)).IsIntegral :=
      algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite A _)
    have h3 := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h2 (⊥ : Ideal (B ⧸ n))
    refine ⟨?_, Module.Finite.of_restrictScalars_finite A _ _⟩
    convert h3 using 1
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot,
      IsScalarTower.algebraMap_apply A B (B ⧸ n)]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  · have := nlst_jacobson_int
    infer_instance

 

private theorem nlst_finite_field (F : Type u) [Field F] [i : Algebra ℤ F]
    [Algebra.FiniteType ℤ F] : Finite F ∧ (ringChar F).Prime := by
  obtain rfl : i = Ring.toIntAlgebra F := Subsingleton.elim _ _
  have := nlst_jacobson_int
  have h1 : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have h2 : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
  have hchar := ringChar.charP F
  have hp : (ringChar F).Prime := by
    refine (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right fun h0 => ?_
    rw [h0] at hchar
    have : CharZero F := CharP.charP_to_charZero F
    refine Int.not_isField (isField_of_isIntegral_of_isField (S := F) ?_ (Field.toIsField F))
    exact (algebraMap ℤ F).injective_int
  refine ⟨?_, hp⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  let := ZMod.algebra F (ringChar F)
  have h3 : Module.Finite (ZMod (ringChar F)) F := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar F))

 

@[book "prop:nlst-z-residue"]
theorem nlst_z_residue :
    (∀ (n : ℕ) (m : Ideal (MvPolynomial (Fin n) ℤ)), m.IsMaximal →
      ∃ p : ℕ, p.Prime ∧ m.comap C = Ideal.span {(p : ℤ)} ∧
        Finite (MvPolynomial (Fin n) ℤ ⧸ m) ∧ CharP (MvPolynomial (Fin n) ℤ ⧸ m) p) ∧
      ∀ (F : Type u) [Field F] [Algebra.FiniteType ℤ F], Finite F := by
  refine ⟨fun n m hm => ?_, fun F _ _ => (nlst_finite_field F).1⟩
  let := Ideal.Quotient.field m
  obtain ⟨h1, h2⟩ := nlst_finite_field (MvPolynomial (Fin n) ℤ ⧸ m)
  have hchar := ringChar.charP (MvPolynomial (Fin n) ℤ ⧸ m)
  refine ⟨_, h2, ?_, h1, hchar⟩
  ext x
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    ← CharP.intCast_eq_zero_iff (MvPolynomial (Fin n) ℤ ⧸ m)]
  have : (Ideal.Quotient.mk m) (C x) = (x : MvPolynomial (Fin n) ℤ ⧸ m) :=
    eq_intCast ((Ideal.Quotient.mk m).comp C) x
  rw [this]

end Math3.A7
```
-/

/-!
## A7 Chapter 7: The principal ideal theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch07PrincipalIdealTheorem.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 7 of A7 Commutative Algebra. The height of an ideal is Mathlib's
`Ideal.height`, which agrees with the height of a prime of Chapter 1. A prime that is minimal over
an ideal `I` is an element of Mathlib's set `Ideal.minimalPrimes I`.

All numbered definitions and statements of the chapter are stated here.

```text
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.A7.Ch06Nullstellensatz

 

namespace Math3.A7

universe u v

 

 

@[book "prop:kpit-avoidance"]
theorem kpit_avoidance {A : Type u} [CommRing A] {n : ℕ} (p : Fin n → Ideal A)
    (hp : ∀ i, (p i).IsPrime) (I : Ideal A) :
    ((I : Set A) ⊆ ⋃ i, (p i : Set A) → ∃ i, I ≤ p i) ∧
      ((∀ i, ¬ I ≤ p i) → ∃ a ∈ I, ∀ i, a ∉ p i) := by
  have key : (I : Set A) ⊆ ⋃ i, (p i : Set A) → ∃ i, I ≤ p i := by
    intro h
    have h1 := (Ideal.subset_union_prime_finite (Set.finite_range p) (f := id) ⊤ ⊤
      (by rintro _ ⟨i, rfl⟩ - -; exact hp i) (I := I)).mp (by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
        exact Set.mem_iUnion₂.mpr ⟨p i, ⟨i, rfl⟩, hi⟩)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
    exact ⟨i, hi⟩
  refine ⟨key, fun h => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := key fun a ha => Set.mem_iUnion.mpr (hne a ha)
  exact h i hi

 

@[book "def:kpit-ideal-height"]
noncomputable abbrev kpitHeight {A : Type u} [CommRing A] (I : Ideal A) : ℕ∞ := I.height

 

theorem kpit_height_eq {A : Type u} [CommRing A] (I : Ideal A) :
    (kpitHeight I = ⨅ (p : PrimeSpectrum A) (_ : I ≤ p.asIdeal), prspHeight p) ∧
      kpitHeight (⊤ : Ideal A) = ⊤ ∧
      ∀ p : PrimeSpectrum A, kpitHeight p.asIdeal = prspHeight p := by
  refine ⟨le_antisymm ?_ ?_, by simp [kpitHeight], fun p => (prsp_height_eq p).2.symm⟩
  · refine le_iInf₂ fun p hp => ?_
    rw [(prsp_height_eq p).2]
    exact Ideal.height_mono hp
  · rw [kpitHeight, Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J hJ => ?_
    refine (iInf₂_le (⟨J, hJ.isPrime⟩ : PrimeSpectrum A) hJ.le).trans ?_
    rw [(prsp_height_eq _).2]

 

@[book "prop:kpit-height-dim"]
theorem kpit_height_add_dim_le {A : Type u} [CommRing A] (I : Ideal A) (hI : I ≠ ⊤) :
    (kpitHeight I : WithBot ℕ∞) + prspDim (A ⧸ I) ≤ prspDim A := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial A := (Ideal.Quotient.mk_surjective (I := I)).nontrivial
  rw [prspDim, prspDim, ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_coheight_of_nonempty,
    ← WithBot.coe_add, ENat.add_iSup, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,
    WithBot.coe_le_coe]
  refine iSup_le fun q => ?_
  let p := PrimeSpectrum.comap (Ideal.Quotient.mk I) q
  have h1 : kpitHeight I ≤ Order.height p := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    refine Ideal.height_mono fun x hx => ?_
    change Ideal.Quotient.mk I x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.asIdeal.zero_mem
  have h2 : Order.coheight q ≤ Order.coheight p :=
    Order.coheight_le_coheight_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) q
  exact (add_le_add h1 h2).trans
    (le_iSup (fun r : PrimeSpectrum A => Order.height r + Order.coheight r) p)

 

section Noetherian

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

 

@[book "thm:kpit-principal"]
theorem kpit_principal (x : A) (p : Ideal A) (hp : p ∈ (Ideal.span {x}).minimalPrimes) :
    kpitHeight p ≤ 1 :=
  Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) p hp

 

@[book "prop:kpit-principal-prime"]
theorem kpit_principal_prime [IsDomain A] :
    (∀ x : A, x ≠ 0 → ¬ IsUnit x → ∀ p ∈ (Ideal.span {x}).minimalPrimes, kpitHeight p = 1) ∧
      ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → p.IsPrincipal → kpitHeight p = 1 := by
  have key : ∀ x : A, x ≠ 0 → ∀ p ∈ (Ideal.span {x}).minimalPrimes, kpitHeight p = 1 := by
    intro x hx p hp
    refine le_antisymm (kpit_principal x p hp) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact hx ((Ideal.mem_bot).mp (hp.le (Ideal.mem_span_singleton_self x)))
  refine ⟨fun x hx _ => key x hx, fun p hp h0 ⟨x, hx⟩ => ?_⟩
  have hx' : p = Ideal.span {x} := hx
  refine key x ?_ p ?_
  · rintro rfl
    exact h0 (by rw [hx', Ideal.span_singleton_eq_bot])
  · rw [← hx', Ideal.minimalPrimes_eq_subsingleton_self]
    rfl

 

@[book "thm:kpit-height"]
theorem kpit_height_le {n : ℕ} (x : Fin n → A) :
    (∀ p ∈ (Ideal.span (Set.range x)).minimalPrimes, kpitHeight p ≤ n) ∧
      (Ideal.span (Set.range x) ≠ ⊤ → kpitHeight (Ideal.span (Set.range x)) ≤ n) := by
  classical
  have h1 : ((Finset.univ.image x : Finset A) : Set A) = Set.range x := by simp
  have h2 : ((Finset.univ.image x).card : ℕ∞) ≤ n := by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  rw [← h1]
  exact ⟨fun p hp => (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans h2,
    fun h => (Ideal.height_span_le_card_of_span_ne_top h).trans h2⟩

 

@[book "cor:kpit-local-finite"]
theorem kpit_local_finite :
    (∀ [IsLocalRing A],
      FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) ∧
        prspDim A ≤ Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A)) ∧
      ∀ p : PrimeSpectrum A, prspHeight p ≠ ⊤ ∧
        ∀ s : Finset A, Ideal.span (s : Set A) = p.asIdeal → prspHeight p ≤ s.card := by
  refine ⟨fun {_} => ⟨inferInstance, ?_⟩, fun p => ⟨?_, fun s hs => ?_⟩⟩
  · rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact ringKrullDim_le_spanFinrank_maximalIdeal A
  · rw [(prsp_height_eq p).2]
    exact Ideal.height_ne_top p.isPrime.ne_top
  · rw [(prsp_height_eq p).2, ← hs]
    exact Ideal.height_span_le_card_of_span_ne_top (hs ▸ p.isPrime.ne_top)

 
private theorem kpit_converse_aux (p : Ideal A) [p.IsPrime] :
    ∀ i : ℕ, (i : ℕ∞) ≤ kpitHeight p → ∃ x : ℕ → A, (∀ j, x j ∈ p) ∧
      ∀ m ≤ i, ∀ q ∈ (Ideal.span (x '' Set.Iio m)).minimalPrimes, kpitHeight q = m
  | 0, _ => by
    refine ⟨fun _ => 0, fun _ => p.zero_mem, fun m hm q hq => ?_⟩
    obtain rfl : m = 0 := by omega
    have := hq.isPrime
    have h0 : (Set.Iio 0 : Set ℕ) = ∅ := by ext; simp
    rw [h0, Set.image_empty, Ideal.span_empty] at hq
    rw [Nat.cast_zero]
    exact Ideal.height_eq_zero_iff.mpr hq
  | i + 1, hi => by
    have hi' : (i : ℕ∞) < kpitHeight p :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) hi
    obtain ⟨x, hx, hq⟩ := kpit_converse_aux p i hi'.le
    let I := Ideal.span (x '' Set.Iio i)
    obtain ⟨a, hap, ha⟩ : ∃ a ∈ p, ∀ q ∈ I.minimalPrimes, a ∉ q := by
      by_contra hne
      push Not at hne
      obtain ⟨q, hqI, hpq⟩ := (Ideal.subset_union_prime_finite
        (Ideal.finite_minimalPrimes_of_isNoetherianRing A I) (f := id) ⊤ ⊤
        (fun q hq _ _ => hq.isPrime) (I := p)).mp fun a ha => by
          obtain ⟨q, hq, haq⟩ := hne a ha
          exact Set.mem_iUnion₂.mpr ⟨q, hq, haq⟩
      have h1 : kpitHeight p ≤ kpitHeight q := Ideal.height_mono hpq
      rw [hq i le_rfl q hqI] at h1
      exact absurd h1 hi'.not_ge
    refine ⟨Function.update x i a, fun j => ?_, fun m hm q hqm => ?_⟩
    · by_cases h : j = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hx j
    have him : ∀ m ≤ i, Function.update x i a '' Set.Iio m = x '' Set.Iio m := by
      intro m hm
      refine Set.image_congr fun j hj => Function.update_of_ne ?_ _ _
      have : j < m := hj
      omega
    rcases Nat.lt_or_ge i m with him' | him'
    · obtain rfl : m = i + 1 := by omega
      have hset : Function.update x i a '' Set.Iio (i + 1) = insert a (x '' Set.Iio i) := by
        rw [← him i le_rfl]
        have : (Set.Iio (i + 1) : Set ℕ) = insert i (Set.Iio i) := by
          ext j
          simp only [Set.mem_Iio, Set.mem_insert_iff]
          omega
        rw [this, Set.image_insert_eq, Function.update_self]
      have hqp := hqm.isPrime
      apply le_antisymm
      · refine (Ideal.height_le_ncard_of_mem_minimalPrimes_span
          ((Set.finite_Iio _).image _) hqm).trans ?_
        have h1 := Set.ncard_image_le (f := Function.update x i a) (Set.finite_Iio (i + 1))
        have h2 : (Set.Iio (i + 1) : Set ℕ).ncard = i + 1 := by
          rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
        rw [h2] at h1
        exact_mod_cast h1
      · rw [hset] at hqm
        have hIq : I ≤ q := (Ideal.span_mono (Set.subset_insert _ _)).trans hqm.le
        obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le hIq
        have hq'p := hq'.isPrime
        have hlt : q' < q := lt_of_le_of_ne hle fun h =>
          ha q' hq' (h ▸ hqm.le (Ideal.subset_span (Set.mem_insert _ _)))
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        rw [show q'.height = i from hq i le_rfl q' hq'] at h1
        exact_mod_cast h1
    · rw [him m him'] at hqm
      exact hq m him' q hqm

 

@[book "thm:kpit-converse"]
theorem kpit_converse :
    (∀ (p : Ideal A) [p.IsPrime] (n : ℕ), kpitHeight p = n →
      ∃ x : Fin n → A, (∀ j, x j ∈ p) ∧ p ∈ (Ideal.span (Set.range x)).minimalPrimes ∧
        ∀ i ≤ n, ∀ q ∈ (Ideal.span (x '' {j | (j : ℕ) < i})).minimalPrimes, kpitHeight q = i) ∧
      ∀ [IsLocalRing A] (d : ℕ), prspDim A = d →
        ∃ x : Fin d → A, (∀ j, x j ∈ IsLocalRing.maximalIdeal A) ∧
          prspRadical (Ideal.span (Set.range x)) = IsLocalRing.maximalIdeal A := by
  have key : ∀ (p : Ideal A) [p.IsPrime] (n : ℕ), kpitHeight p = n →
      ∃ x : Fin n → A, (∀ j, x j ∈ p) ∧ p ∈ (Ideal.span (Set.range x)).minimalPrimes ∧
        ∀ i ≤ n, ∀ q ∈ (Ideal.span (x '' {j | (j : ℕ) < i})).minimalPrimes,
          kpitHeight q = i := by
    intro p _ n hn
    obtain ⟨x, hx, hq⟩ := kpit_converse_aux p n hn.ge
    have him : ∀ i ≤ n, (fun j : Fin n => x j) '' {j | (j : ℕ) < i} = x '' Set.Iio i := by
      intro i hi
      ext a
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, lt_of_lt_of_le hj hi⟩, hj, rfl⟩
    have hrange : Set.range (fun j : Fin n => x j) = x '' Set.Iio n := by
      rw [← him n le_rfl, ← Set.image_univ]
      congr 1
      ext j
      simp
    refine ⟨fun j => x j, fun j => hx j, ?_, fun i hi q hqi => ?_⟩
    · have hle : Ideal.span (Set.range fun j : Fin n => x j) ≤ p := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hx j
      refine Ideal.mem_minimalPrimes_of_height_le hle ?_
      rw [show p.height = n from hn, Ideal.height_eq_inf_minimalPrimes, hrange]
      exact le_iInf₂ fun q hqn => (hq n le_rfl q hqn).ge
    · rw [him i hi] at hqi
      exact hq i hi q hqi
  refine ⟨key, fun {_} d hd => ?_⟩
  have h1 : kpitHeight (IsLocalRing.maximalIdeal A) = d := by
    have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [show ringKrullDim A = d from hd] at h2
    exact_mod_cast h2
  obtain ⟨x, hx, hmin, -⟩ := key (IsLocalRing.maximalIdeal A) d h1
  refine ⟨x, hx, ?_⟩
  rw [prspRadical, Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨hmin.le, hmin.isPrime⟩) (le_sInf ?_)
  rintro q ⟨hq, hqp⟩
  exact hmin.2 ⟨hqp, hq⟩ (IsLocalRing.le_maximalIdeal hqp.ne_top)

 

@[book "prop:kpit-ufd"]
theorem kpit_ufd [IsDomain A] :
    UniqueFactorizationMonoid A ↔
      ∀ p : PrimeSpectrum A, prspHeight p = 1 → p.asIdeal.IsPrincipal := by
  rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
  constructor
  · intro h p hp
    rw [(prsp_height_eq p).2] at hp
    exact h p.asIdeal hp
  · intro h p hp h1
    refine h ⟨p, hp⟩ ?_
    rw [(prsp_height_eq _).2]
    exact h1

 

@[book "thm:kpit-polynomial"]
theorem kpit_polynomial : prspDim (Polynomial A) = prspDim A + 1 :=
  Polynomial.ringKrullDim_of_isNoetherianRing

end Noetherian

 

@[book "prop:kpit-fibre-dimension"]
theorem kpit_fibre_dimension (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    prspDim B ≤
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  have h0 : IsLocalHom (algebraMap A B) ↔ I ≤ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 3
  have hI : I ≤ IsLocalRing.maximalIdeal B := h0.mp inferInstance
  have h1 := Ideal.height_le_height_add_of_liesOver (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal B)
  have h2 : (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk I) ≠ ⊤ := by
    refine (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_).ne_top
    rwa [Ideal.mk_ker]
  rw [prspDim, prspDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)]
  refine le_trans (WithBot.coe_le_coe.mpr h1) ?_
  rw [WithBot.coe_add]
  gcongr
  exact Ideal.height_le_ringKrullDim_of_ne_top h2

 

section Cubic

open MvPolynomial

variable (k : Type u) [Field k]

 

noncomputable def kpitCubicHom : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]

 
private noncomputable def kpitMinors : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2}

 
private noncomputable def kpitIncl : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k :=
  aeval ![X 0, X 3]

variable {k}

private theorem kpit_minors_le : kpitMinors k ≤ RingHom.ker (kpitCubicHom k) := by
  rw [kpitMinors, Ideal.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
    simp [kpitCubicHom] <;> ring

 
private theorem kpit_normal (f : MvPolynomial (Fin 4) k) :
    ∃ a b c : MvPolynomial (Fin 2) k,
      f - (kpitIncl k a + X 1 * kpitIncl k b + X 2 * kpitIncl k c) ∈ kpitMinors k := by
  have h1 : (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have h2 : (X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have h3 : (X 1 * X 3 - X 2 ^ 2 : MvPolynomial (Fin 4) k) ∈ kpitMinors k :=
    Ideal.subset_span (by simp)
  have e0 : kpitIncl k (X 0) = X 0 := by simp [kpitIncl]
  have e1 : kpitIncl k (X 1) = X 3 := by simp [kpitIncl]
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 0, 0, ?_⟩
    have : kpitIncl k (C r) = C r := (kpitIncl k).commutes r
    simp [this]
  | add p q hp hq =>
    obtain ⟨a, b, c, hp⟩ := hp
    obtain ⟨a', b', c', hq⟩ := hq
    refine ⟨a + a', b + b', c + c', ?_⟩
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, c, hp⟩ := hp
    have hi := Ideal.mul_mem_right (X i) _ hp
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    · refine ⟨a * X 0, b * X 0, c * X 0, ?_⟩
      convert hi using 1
      simp only [map_mul, e0]
      ring
    · refine ⟨X 0 * X 1 * c, a, X 0 * b, ?_⟩
      convert Ideal.sub_mem _ (Ideal.sub_mem _ hi (Ideal.mul_mem_right (kpitIncl k b) _ h1))
        (Ideal.mul_mem_right (kpitIncl k c) _ h2) using 1
      simp only [map_mul, e0, e1]
      ring
    · refine ⟨X 0 * X 1 * b, X 1 * c, a, ?_⟩
      convert Ideal.sub_mem _ (Ideal.sub_mem _ hi (Ideal.mul_mem_right (kpitIncl k b) _ h2))
        (Ideal.mul_mem_right (kpitIncl k c) _ h3) using 1
      simp only [map_mul, e0, e1]
      ring
    · refine ⟨a * X 1, b * X 1, c * X 1, ?_⟩
      convert hi using 1
      simp only [map_mul, e1]
      ring

 
private theorem kpit_coeff_zero (g : MvPolynomial (Fin 2) k) (e m : Fin 2 →₀ ℕ)
    (h : ¬ m 0 ≡ e 0 [MOD 3]) :
      (monomial e 1 * expand 3 g : MvPolynomial (Fin 2) k).coeff m = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with hle
  · rw [one_mul]
    refine coeff_expand_of_not_dvd g (i := 0) fun hd => h ?_
    rw [Finsupp.tsub_apply] at hd
    exact ((Nat.modEq_iff_dvd' (hle 0)).mpr hd).symm
  · rfl

private theorem kpit_coeff_eq (g : MvPolynomial (Fin 2) k) (e m : Fin 2 →₀ ℕ) :
    (monomial e 1 * expand 3 g : MvPolynomial (Fin 2) k).coeff (e + 3 • m) = g.coeff m := by
  rw [coeff_monomial_mul, one_mul, coeff_expand_smul _ (by norm_num)]

 
private theorem kpit_independent (a b c : MvPolynomial (Fin 2) k)
    (h : kpitCubicHom k (kpitIncl k a + X 1 * kpitIncl k b + X 2 * kpitIncl k c) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 : ∀ g, kpitCubicHom k (kpitIncl k g) = expand 3 g := by
    intro g
    rw [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [kpitCubicHom, kpitIncl]
  let e0 : Fin 2 →₀ ℕ := 0
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hE : (monomial e0 1 * expand 3 a + monomial e1 1 * expand 3 b + monomial e2 1 * expand 3 c :
      MvPolynomial (Fin 2) k) = 0 := by
    rw [← h, map_add, map_add, map_mul, map_mul, h0, h0, h0]
    have m1 : (monomial e1 1 : MvPolynomial (Fin 2) k) = X 0 ^ 2 * X 1 ^ 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have x1 : kpitCubicHom k (X 1) = monomial e1 1 := by
      rw [m1]
      simp [kpitCubicHom]
    have m2 : (monomial e2 1 : MvPolynomial (Fin 2) k) = X 0 ^ 1 * X 1 ^ 2 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have x2 : kpitCubicHom k (X 2) = monomial e2 1 := by
      rw [m2]
      simp [kpitCubicHom]
    rw [x1, x2]
    simp [e0]
  have v0 : e0 0 = 0 := rfl
  have v1 : e1 0 = 2 := by simp [e1]
  have v2 : e2 0 = 1 := by simp [e2]
  have hm : ∀ (e m : Fin 2 →₀ ℕ), (e + 3 • m) 0 % 3 = e 0 % 3 := by
    intro e m
    simp
  refine ⟨?_, ?_, ?_⟩ <;> ext m <;> change _ = (0 : k)
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e0 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero b e1 _ (by
      rw [Nat.ModEq, hm, v0, v1]; decide), kpit_coeff_zero c e2 _ (by
      rw [Nat.ModEq, hm, v0, v2]; decide), add_zero, add_zero] at this
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e1 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero a e0 _ (by
      rw [Nat.ModEq, hm, v0, v1]; decide), kpit_coeff_zero c e2 _ (by
      rw [Nat.ModEq, hm, v1, v2]; decide), add_zero, zero_add] at this
  · have := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (e2 + 3 • m)) hE
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rwa [kpit_coeff_eq, kpit_coeff_zero a e0 _ (by
      rw [Nat.ModEq, hm, v0, v2]; decide), kpit_coeff_zero b e1 _ (by
      rw [Nat.ModEq, hm, v1, v2]; decide), zero_add, zero_add] at this

private theorem kpit_ker_eq : RingHom.ker (kpitCubicHom k) = kpitMinors k := by
  refine le_antisymm (fun f hf => ?_) kpit_minors_le
  obtain ⟨a, b, c, h⟩ := kpit_normal f
  have h1 := kpit_minors_le h
  rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.mp hf, zero_sub, neg_eq_zero] at h1
  obtain ⟨rfl, rfl, rfl⟩ := kpit_independent a b c h1
  simpa using h

 
private theorem kpit_dim_quotient :
    prspDim (MvPolynomial (Fin 4) k ⧸ RingHom.ker (kpitCubicHom k)) = 2 := by
  let S := (kpitCubicHom k).range
  have hX : ∀ i : Fin 2, IsIntegral S (X i : MvPolynomial (Fin 2) k) := by
    intro i
    refine IsIntegral.of_pow (n := 3) (by norm_num) ?_
    have : (X i ^ 3 : MvPolynomial (Fin 2) k) ∈ S := by
      fin_cases i
      · exact ⟨X 0, by simp [kpitCubicHom]⟩
      · exact ⟨X 3, by simp [kpitCubicHom]⟩
    exact isIntegral_algebraMap (R := S) (x := ⟨_, this⟩)
  have hint : Algebra.IsIntegral S (MvPolynomial (Fin 2) k) := by
    refine ⟨fun f => ?_⟩
    have hle : Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ≤
        (integralClosure S (MvPolynomial (Fin 2) k)).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact hX i
    exact hle (MvPolynomial.adjoin_range_X (R := k) (σ := Fin 2) ▸ Algebra.mem_top)
  have hf : FaithfulSMul S (MvPolynomial (Fin 2) k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have h1 := (nlst_polynomial_dimension.{u, u} k 2).1.1
  rw [intx_dimension S (MvPolynomial (Fin 2) k)] at h1
  exact (ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientKerEquivRange (kpitCubicHom k)).toRingEquiv).trans (h1.trans Nat.cast_ofNat)

 
private noncomputable def kpitQuadric : MvPolynomial (Fin 4) k →ₗ[k] (Fin 3 → k) :=
  LinearMap.pi ![lcoeff k (Finsupp.single 1 1 + Finsupp.single 1 1),
    lcoeff k (Finsupp.single 1 1 + Finsupp.single 2 1),
    lcoeff k (Finsupp.single 2 1 + Finsupp.single 2 1)]

private theorem kpit_coeff_self (r : MvPolynomial (Fin 4) k) (i j : Fin 4) :
    (r * (X i * X j)).coeff (Finsupp.single i 1 + Finsupp.single j 1) = constantCoeff r := by
  have h : (X i * X j : MvPolynomial (Fin 4) k) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  have h1 := coeff_mul_monomial (0 : Fin 4 →₀ ℕ) (Finsupp.single i 1 + Finsupp.single j 1) (1 : k) r
  rw [zero_add, mul_one] at h1
  rw [h, h1, constantCoeff_eq]

private theorem kpit_coeff_other (r : MvPolynomial (Fin 4) k) (i j a b l : Fin 4)
    (h : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) l <
      (Finsupp.single a 1 + Finsupp.single b 1 : Fin 4 →₀ ℕ) l) :
    (r * (X a * X b)).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  have h1 : (X a * X b : MvPolynomial (Fin 4) k) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [h1, coeff_mul_monomial', ite_eq_right fun hle => (hle l).not_gt h]

private theorem kpit_quadric_apply (r : MvPolynomial (Fin 4) k) :
    kpitQuadric (r * (X 0 * X 2 - X 1 ^ 2)) = ![-constantCoeff r, 0, 0] ∧
      kpitQuadric (r * (X 0 * X 3 - X 1 * X 2)) = ![0, -constantCoeff r, 0] ∧
      kpitQuadric (r * (X 1 * X 3 - X 2 ^ 2)) = ![0, 0, -constantCoeff r] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp only [kpitQuadric, sq, mul_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 0 2 0 (by simp), kpit_coeff_self, zero_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 0 2 0 (by simp),
      kpit_coeff_other r 1 2 1 1 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 0 2 0 (by simp),
      kpit_coeff_other r 2 2 1 1 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 0 3 0 (by simp),
      kpit_coeff_other r 1 1 1 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 0 3 0 (by simp), kpit_coeff_self, zero_sub]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 0 3 0 (by simp),
      kpit_coeff_other r 2 2 1 2 1 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 1 1 3 3 (by simp),
      kpit_coeff_other r 1 1 2 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 1 2 1 3 3 (by simp),
      kpit_coeff_other r 1 2 2 2 2 (by simp), sub_zero]
  · change (_ - _ : MvPolynomial (Fin 4) k).coeff _ = -constantCoeff r
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      kpit_coeff_other r 2 2 1 3 3 (by simp), kpit_coeff_self, zero_sub]

 
private theorem kpit_quadric_mul (h : MvPolynomial (Fin 4) k) (hh : h ∈ kpitMinors k) :
    ∀ r, kpitQuadric (r * h) = constantCoeff r • kpitQuadric h := by
  rw [kpitMinors] at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
    intro r
    have h1 := kpit_quadric_apply r
    have h2 := kpit_quadric_apply (1 : MvPolynomial (Fin 4) k)
    simp only [one_mul, map_one] at h2
    rcases hh with rfl | rfl | rfl
    · rw [h1.1, h2.1]
      simp
    · rw [h1.2.1, h2.2.1]
      simp
    · rw [h1.2.2, h2.2.2]
      simp
  | zero => simp
  | add a b _ _ ha hb =>
    intro r
    rw [mul_add, map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha =>
    intro r
    rw [smul_eq_mul, ← mul_assoc, ha, ha, map_mul, mul_smul]

variable (k) in
 

@[book "prop:kpit-twisted-cubic"]
theorem kpit_twisted_cubic :
    (RingHom.ker (kpitCubicHom k) =
        Ideal.span {X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2} ∧
      (RingHom.ker (kpitCubicHom k)).IsPrime) ∧
      kpitHeight (RingHom.ker (kpitCubicHom k)) = 2 ∧
      ∀ f g : MvPolynomial (Fin 4) k, RingHom.ker (kpitCubicHom k) ≠ Ideal.span {f, g} := by
  have hprime : (RingHom.ker (kpitCubicHom k)).IsPrime := RingHom.ker_isPrime _
  refine ⟨⟨kpit_ker_eq, hprime⟩, ?_, fun f g hfg => ?_⟩
  · have h1 := (nlst_catenary k (MvPolynomial (Fin 4) k)).1 ⟨_, hprime⟩
    have h3 : prspHeight (⟨_, hprime⟩ : PrimeSpectrum (MvPolynomial (Fin 4) k)) =
        kpitHeight (RingHom.ker (kpitCubicHom k)) := (prsp_height_eq _).2
    rw [kpit_dim_quotient, (nlst_polynomial_dimension.{u, u} k 4).1.1, h3] at h1
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hprime.ne_top)
    rw [kpitHeight, ← hm] at h1 ⊢
    have h4 : (((m + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((4 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, WithBot.coe_add]
      exact h1
    have h2 : m + 2 = 4 := Nat.cast_injective (WithBot.coe_injective h4)
    obtain rfl : m = 2 := by omega
    rfl
  · let b : Fin 2 → Fin 3 → k := ![kpitQuadric f, kpitQuadric g]
    have hmem : ∀ h ∈ kpitMinors k, kpitQuadric h ∈ Submodule.span k (Set.range b) := by
      intro h hh
      rw [← kpit_ker_eq, hfg] at hh
      obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hh
      have hf : f ∈ kpitMinors k := by
        rw [← kpit_ker_eq, hfg]
        exact Ideal.subset_span (by simp)
      have hg : g ∈ kpitMinors k := by
        rw [← kpit_ker_eq, hfg]
        exact Ideal.subset_span (by simp)
      rw [map_add, kpit_quadric_mul f hf, kpit_quadric_mul g hg]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have htop : Submodule.span k (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨h1, h2, h3⟩ := kpit_quadric_apply (1 : MvPolynomial (Fin 4) k)
      simp only [one_mul, map_one] at h1 h2 h3
      have hv : v = -v 0 • ![(-1 : k), 0, 0] + -v 1 • ![(0 : k), -1, 0] +
          -v 2 • ![(0 : k), 0, -1] := by
        funext i
        fin_cases i <;> simp
      rw [hv, ← h1, ← h2, ← h3]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_) <;>
        exact hmem _ (Ideal.subset_span (by simp))
    have h1 := finrank_range_le_card (R := k) b
    rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega

end Cubic

end Math3.A7
```
-/

/-!
## A7 Chapter 8: Completion

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch08Completion.lean) · 24 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 8 of A7 Commutative Algebra. The completion `M̂` of a module `M` at an
ideal `I` is Mathlib's `AdicCompletion I M`, the module of the compatible families in the quotients
`M / I^n M`. The submodule `I^n M` is `I ^ n • ⊤`. A filtration is Mathlib's `Ideal.Filtration`.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Dynamics.Newton
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

open Polynomial TensorProduct

universe u v w

 

 

@[book "def:acmp-filtration"]
abbrev AcmpFiltration {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  I.Filtration M

 

@[book "def:acmp-adic-topology"]
abbrev acmpAdicTopology {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : TopologicalSpace M :=
  I.adicModuleTopology M

 

@[book "def:acmp-stable"]
abbrev AcmpStable {A : Type u} [CommRing A] {I : Ideal A} {M : Type v} [AddCommGroup M]
    [Module A M] (F : AcmpFiltration I M) : Prop :=
  F.Stable

section Topology

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

 
theorem acmp_nhds_zero :
    (@nhds M (acmpAdicTopology I M) 0).HasBasis (fun _ : ℕ => True)
      fun n => ((I ^ n • ⊤ : Submodule A M) : Set M) := by
  let _ : TopologicalSpace A := I.adic_basis.topology
  refine ⟨fun U => ?_⟩
  rw [(I.ringFilterBasis.moduleFilterBasis
    (I.adic_module_basis M)).toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff]
  constructor
  · rintro ⟨V, ⟨i, rfl⟩, h⟩
    exact ⟨i, trivial, h⟩
  · rintro ⟨i, -, h⟩
    exact ⟨_, ⟨i, rfl⟩, h⟩

variable {I M}

 

@[book "prop:acmp-same-topology"]
theorem acmp_same_topology (F F' : AcmpFiltration I M) (hF : AcmpStable F) (hF' : AcmpStable F')
    (h0 : F.N 0 = ⊤) (h0' : F'.N 0 = ⊤) :
    (∃ c, ∀ n, F.N (n + c) ≤ F'.N n ∧ F'.N (n + c) ≤ F.N n) ∧
      (@nhds M (acmpAdicTopology I M) 0).HasBasis (fun _ : ℕ => True)
        fun n => (F.N n : Set M) := by
  refine ⟨hF.bounded_difference hF' (h0.trans h0'.symm), ?_⟩
  obtain ⟨c, hc⟩ := hF.bounded_difference (I.stableFiltration_stable (⊤ : Submodule A M))
    (by simp [h0])
  refine (acmp_nhds_zero I M).to_hasBasis (fun n _ => ⟨n + c, trivial, ?_⟩)
    (fun n _ => ⟨n + c, trivial, ?_⟩)
  · exact (hc n).1
  · exact (hc n).2

end Topology

 

 

@[book "def:acmp-completion"]
abbrev AcmpCompletion {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  AdicCompletion I M

section Compare

variable {A : Type u} [CommRing A] {I : Ideal A} {M : Type v} [AddCommGroup M] [Module A M]

 
def acmpLimit (F : ℕ → Submodule A M) (hF : Antitone F) : Submodule A (∀ n, M ⧸ F n) where
  carrier := { x | ∀ m n (h : m ≤ n), Submodule.factor (hF h) (x n) = x m }
  zero_mem' m n h := by rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  add_mem' hx hy m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hx m n h, hy m n h]
  smul_mem' c x hx m n h := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx m n h]

 

def acmpCompare (F : ℕ → Submodule A M) (hF : Antitone F)
    (h : ∀ n, (I ^ n • ⊤ : Submodule A M) ≤ F n) : AdicCompletion I M →ₗ[A] acmpLimit F hF where
  toFun x := ⟨fun n => Submodule.factor (h n) (x.val n), fun m n hmn => by
    have h1 := x.2 hmn
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.1 n)
    rw [← ha] at h1
    change Submodule.factor (hF hmn) (Submodule.factor (h n) (x.1 n)) =
      Submodule.factor (h m) (x.1 m)
    rw [← h1, ← ha]
    rfl⟩
  map_add' x y := by
    ext n
    exact map_add (Submodule.factor (h n)) (x.val n) (y.val n)
  map_smul' c x := by
    ext n
    exact map_smul (Submodule.factor (h n)) c (x.val n)

 

@[book "lem:acmp-compare"]
theorem acmp_compare (F : ℕ → Submodule A M) (hF : Antitone F)
    (h : ∀ n, (I ^ n • ⊤ : Submodule A M) ≤ F n) (c : ℕ)
    (hc : ∀ n, F (n + c) ≤ (I ^ n • ⊤ : Submodule A M)) :
    Function.Bijective (acmpCompare F hF h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine AdicCompletion.ext fun n => ?_
    have h1 : Submodule.factor (h (n + c)) (x.1 (n + c)) = 0 :=
      congrFun (congrArg Subtype.val hx) (n + c)
    have h2 := x.2 (Nat.le_add_right n c)
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.1 (n + c))
    rw [← ha] at h1 h2
    have h3 : a ∈ F (n + c) := (Submodule.Quotient.mk_eq_zero _).mp h1
    refine h2.symm.trans ?_
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hc n h3)
  · intro y
    refine ⟨⟨fun n => Submodule.factor (hc n) (y.1 (n + c)), fun {m n} hmn => ?_⟩, ?_⟩
    · have h1 := y.2 (m + c) (n + c) (Nat.add_le_add_right hmn c)
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (y.1 (n + c))
      change AdicCompletion.transitionMap I M hmn (Submodule.factor (hc n) (y.1 (n + c))) =
        Submodule.factor (hc m) (y.1 (m + c))
      rw [← ha] at h1
      rw [← h1, ← ha]
      rfl
    · refine Subtype.ext (funext fun n => ?_)
      have h1 := y.2 n (n + c) (Nat.le_add_right n c)
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (y.1 (n + c))
      change Submodule.factor (h n) (Submodule.factor (hc n) (y.1 (n + c))) = y.1 n
      rw [← h1, ← ha]
      rfl

end Compare

 

@[book "prop:acmp-power-series"]
theorem acmp_power_series (A : Type u) [CommRing A] (σ : Type v) [Finite σ] :
    ∃ e : MvPowerSeries σ A ≃ₐ[MvPolynomial σ A]
        AdicCompletion (MvPolynomial.idealOfVars σ A) (MvPolynomial σ A),
      ∀ p : MvPolynomial σ A, e (p : MvPowerSeries σ A) = AdicCompletion.of _ _ p :=
  ⟨MvPowerSeries.toAdicCompletionAlgEquiv σ A, fun p => MvPowerSeries.toAdicCompletion_coe p⟩

 

@[book "def:acmp-complete-local"]
abbrev AcmpComplete {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Prop :=
  IsAdicComplete I M

 
theorem acmp_complete_iff {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : AcmpComplete I M ↔ Function.Bijective (AdicCompletion.of I M) :=
  AdicCompletion.of_bijective_iff.symm

 

@[book "def:acmp-complete-local"]
class AcmpCompleteLocalRing (A : Type u) [CommRing A] : Prop extends IsLocalRing A where
  complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A

 

@[book "prop:acmp-complete"]
theorem acmp_complete {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG) (M : Type v)
    [AddCommGroup M] [Module A M] :
    (∀ n, LinearMap.ker (AdicCompletion.eval I M n) = I ^ n • ⊤) ∧
      (∀ n, Nonempty ((AdicCompletion I M ⧸ (I ^ n • ⊤ : Submodule A (AdicCompletion I M))) ≃ₗ[A]
        M ⧸ (I ^ n • ⊤ : Submodule A M))) ∧
      IsAdicComplete I (AdicCompletion I M) ∧
      IsAdicComplete (I.map (algebraMap A (AdicCompletion I A))) (AdicCompletion I A) := by
  refine ⟨fun n => (AdicCompletion.pow_smul_top_eq_ker_eval hI).symm, fun n => ?_,
    AdicCompletion.isAdicComplete hI, AdicCompletion.isAdicComplete_self I hI⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ (AdicCompletion.pow_smul_top_eq_ker_eval hI)).trans
    ((AdicCompletion.eval I M n).quotKerEquivOfSurjective (AdicCompletion.eval_surjective I M n))⟩

section Local

variable {A : Type u} [CommRing A] (m : Ideal A) [m.IsMaximal]

 

theorem acmp_isUnit (x : AdicCompletion m A) (hx : AdicCompletion.evalOneₐ m x ≠ 0) :
    IsUnit x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective m A x
  have hstep : ∀ n k, n ≤ k → f n - f k ∈ m ^ n := fun n k hnk => by
    have h := SModEq.sub_mem.mp (f.2 hnk)
    rwa [smul_eq_mul, Ideal.mul_top] at h
  have h1 : f 1 ∉ m := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hf : ∀ n, 1 ≤ n → f n ∉ m := fun n hn h => h1 (by
    have h2 := hstep 1 n hn
    rw [pow_one] at h2
    simpa using m.add_mem h2 h)
  have hinv : ∀ n, ∃ b, f n * b - 1 ∈ m ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp⟩
    · obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv ‹m.IsMaximal› (hf n hn)
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow 1 i n
      refine ⟨y * c, ?_⟩
      have h2 : f n * (y * c) - 1 = -i ^ n := by
        rw [one_pow] at hc
        linear_combination c * hyi - hc
      rw [h2]
      exact neg_mem (Ideal.pow_mem_pow hi n)
  choose b hb using hinv
  have hbc : ∀ n, b n ≡ b (n + 1) [SMOD (m ^ n • ⊤ : Submodule A A)] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h2 := hstep n (n + 1) n.le_succ
    have h3 := hb n
    have h4 := Ideal.pow_le_pow_right n.le_succ (hb (n + 1))
    have h5 : b n - b (n + 1) = b (n + 1) * (f n * b n - 1) - b n * (f (n + 1) * b (n + 1) - 1) -
        b n * b (n + 1) * (f n - f (n + 1)) := by ring
    rw [h5]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ h3) (Ideal.mul_mem_left _ _ h4))
      (Ideal.mul_mem_left _ _ h2)
  refine IsUnit.of_mul_eq_one
    (AdicCompletion.mk m A (AdicCompletion.AdicCauchySequence.mk m A b hbc)) ?_
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_mul, map_one, AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, ← map_mul,
    ← map_one (Ideal.Quotient.mk (m ^ n))]
  exact Ideal.Quotient.eq.mpr (hb n)

 
theorem acmp_isLocalRing : IsLocalRing (AdicCompletion m A) := by
  have hn : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top ‹_›)
  have : Nontrivial (AdicCompletion m A) :=
    (AdicCompletion.evalOneₐ m).toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : AdicCompletion.evalOneₐ m a = 0
  · refine Or.inr (acmp_isUnit m _ ?_)
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (acmp_isUnit m _ h)

 

@[book "prop:acmp-local"]
theorem acmp_local :
    ∃ _ : IsLocalRing (AdicCompletion m A),
      (IsLocalRing.maximalIdeal (AdicCompletion m A) =
          RingHom.ker (AdicCompletion.evalOneₐ m).toRingHom ∧
        Nonempty (IsLocalRing.ResidueField (AdicCompletion m A) ≃+* A ⧸ m)) ∧
      (m.FG → IsLocalRing.maximalIdeal (AdicCompletion m A) =
          m.map (algebraMap A (AdicCompletion m A)) ∧
        AcmpCompleteLocalRing (AdicCompletion m A)) := by
  have hl := acmp_isLocalRing m
  have hn : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top ‹_›)
  have hker : IsLocalRing.maximalIdeal (AdicCompletion m A) =
      RingHom.ker (AdicCompletion.evalOneₐ m).toRingHom := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker]
    constructor
    · intro h
      by_contra h0
      exact h (acmp_isUnit m x h0)
    · intro h0 h
      have h1 := h.map (AdicCompletion.evalOneₐ m).toRingHom
      rw [h0] at h1
      exact not_isUnit_zero h1
  refine ⟨hl, ⟨hker, ⟨(Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective m))⟩⟩,
    fun hm => ?_⟩
  have hmap := hker.trans (AdicCompletion.ker_evalOneₐ_eq_map m hm)
  refine ⟨hmap, ⟨?_⟩⟩
  rw [hmap]
  exact AdicCompletion.isAdicComplete_self m hm

end Local

 

 

@[book "def:acmp-rees-algebra"]
abbrev acmpRees {A : Type u} [CommRing A] (I : Ideal A) : Subalgebra A A[X] :=
  reesAlgebra I

 
@[book "prop:acmp-rees-noetherian"]
theorem acmp_rees_noetherian (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (acmpRees I) :=
  inferInstance

section ArtinRees

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {M : Type v}
  [AddCommGroup M] [Module A M] [Module.Finite A M]

variable {I} in
 

@[book "lem:acmp-stable-finite"]
theorem acmp_stable_finite (F : AcmpFiltration I M) : AcmpStable F ↔ F.submodule.FG :=
  (F.submodule_fg_iff_stable fun _ => IsNoetherian.noetherian _).symm

 

@[book "thm:acmp-artin-rees"]
theorem acmp_artin_rees (N : Submodule A M) :
    AcmpStable (I.trivialFiltration N ⊓ I.stableFiltration ⊤) ∧
      ∃ c, ∀ n ≥ c,
        N ⊓ (I ^ n • ⊤ : Submodule A M) = I ^ (n - c) • (N ⊓ (I ^ c • ⊤ : Submodule A M)) ∧
        I ^ n • N ≤ N ⊓ (I ^ n • ⊤ : Submodule A M) ∧
        N ⊓ (I ^ n • ⊤ : Submodule A M) ≤ I ^ (n - c) • N := by
  refine ⟨Ideal.Filtration.Stable.inter_left _ (I.stableFiltration_stable ⊤), ?_⟩
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul N
  refine ⟨c, fun n hn => ?_⟩
  have h1 : N ⊓ (I ^ n • ⊤ : Submodule A M) =
      I ^ (n - c) • (N ⊓ (I ^ c • ⊤ : Submodule A M)) := by
    rw [inf_comm, hc n hn, inf_comm]
  refine ⟨h1, le_inf Submodule.smul_le_right (smul_mono_right _ le_top), ?_⟩
  rw [h1]
  exact smul_mono_right _ inf_le_left

end ArtinRees

 

section Towers

variable {P : ℕ → Type u} {Q : ℕ → Type v} {R : ℕ → Type w} [∀ n, AddCommGroup (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, AddCommGroup (R n)]

 
def acmpTowerLimit (p : ∀ n, P (n + 1) →+ P n) : AddSubgroup (∀ n, P n) where
  carrier := { x | ∀ n, p n (x (n + 1)) = x n }
  zero_mem' n := by simp
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  neg_mem' hx n := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx n]

 
def acmpTowerMap {p : ∀ n, P (n + 1) →+ P n} {q : ∀ n, Q (n + 1) →+ Q n} (i : ∀ n, P n →+ Q n)
    (hi : ∀ n x, i n (p n x) = q n (i (n + 1) x)) : acmpTowerLimit p →+ acmpTowerLimit q where
  toFun x := ⟨fun n => i n (x.1 n), fun n => by rw [← hi, x.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (i n))
  map_add' x y := Subtype.ext (funext fun n => map_add (i n) (x.1 n) (y.1 n))

 

@[book "lem:acmp-limit"]
theorem acmp_limit {p : ∀ n, P (n + 1) →+ P n} {q : ∀ n, Q (n + 1) →+ Q n}
    {r : ∀ n, R (n + 1) →+ R n} (i : ∀ n, P n →+ Q n) (j : ∀ n, Q n →+ R n)
    (hi : ∀ n x, i n (p n x) = q n (i (n + 1) x)) (hj : ∀ n x, j n (q n x) = r n (j (n + 1) x))
    (hinj : ∀ n, Function.Injective (i n)) (hex : ∀ n, Function.Exact (i n) (j n))
    (hsurj : ∀ n, Function.Surjective (j n)) (hp : ∀ n, Function.Surjective (p n)) :
    Function.Injective (acmpTowerMap i hi) ∧
      Function.Exact (acmpTowerMap i hi) (acmpTowerMap j hj) ∧
      Function.Surjective (acmpTowerMap j hj) := by
  refine ⟨fun x y h => ?_, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_⟩
  · exact Subtype.ext (funext fun n => hinj n (congrFun (congrArg Subtype.val h) n))
  · have h1 : ∀ n, ∃ x, i n x = y.1 n := fun n =>
      (hex n (y.1 n)).mp (congrFun (congrArg Subtype.val h) n)
    choose x hx using h1
    refine ⟨⟨x, fun n => hinj n ?_⟩, Subtype.ext (funext hx)⟩
    rw [hi, hx, hx, y.2 n]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun n => (hex n _).mpr ⟨x.1 n, rfl⟩)
  · have hstep : ∀ n (y : { y : Q n // j n y = z.1 n }),
        ∃ y' : { y : Q (n + 1) // j (n + 1) y = z.1 (n + 1) }, q n y'.1 = y.1 := by
      rintro n ⟨y, hy⟩
      obtain ⟨y', hy'⟩ := hsurj (n + 1) (z.1 (n + 1))
      have h1 : j n (q n y' - y) = 0 := by rw [map_sub, hj, hy', z.2 n, hy, sub_self]
      obtain ⟨x, hx⟩ := (hex n _).mp h1
      obtain ⟨x', rfl⟩ := hp n x
      refine ⟨⟨y' - i (n + 1) x', ?_⟩, ?_⟩
      · rw [map_sub, hy', (hex (n + 1) _).mpr ⟨x', rfl⟩, sub_zero]
      · change q n (y' - i (n + 1) x') = y
        rw [map_sub, ← hi, hx, sub_sub_cancel]
    choose s hs using hstep
    obtain ⟨y0, hy0⟩ := hsurj 0 (z.1 0)
    obtain ⟨y, hy⟩ : ∃ y : ∀ n, { y : Q n // j n y = z.1 n }, ∀ n, q n (y (n + 1)).1 = (y n).1 :=
      ⟨fun n => Nat.rec (motive := fun n => { y : Q n // j n y = z.1 n }) ⟨y0, hy0⟩
        (fun n y => s n y) n, fun n => hs n _⟩
    exact ⟨⟨fun n => (y n).1, hy⟩, Subtype.ext (funext fun n => (y n).2)⟩

end Towers

section Exact

variable {A : Type u} [CommRing A] (I : Ideal A)

 

@[book "thm:acmp-exact"]
theorem acmp_exact {N M L : Type u} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [AddCommGroup L] [Module A L] (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Surjective (AdicCompletion.map I g) ∧
      (IsNoetherianRing A → Module.Finite A M →
        Function.Injective (AdicCompletion.map I f) ∧
          Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) ∧
          Function.Surjective (AdicCompletion.map I g)) := by
  refine ⟨AdicCompletion.map_surjective I hg, fun _ _ => ?_⟩
  exact ⟨AdicCompletion.map_injective I hf, AdicCompletion.map_exact hf hfg hg,
    AdicCompletion.map_surjective I hg⟩

 

@[book "prop:acmp-tensor"]
theorem acmp_tensor (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Function.Surjective (AdicCompletion.ofTensorProduct I M) ∧
      (IsNoetherianRing A → Function.Bijective (AdicCompletion.ofTensorProduct I M)) :=
  ⟨AdicCompletion.ofTensorProduct_surjective_of_finite I M,
    fun _ => AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M⟩

end Exact

 

section Noetherian

variable {R : Type u} [CommRing R]

 

abbrev acmpGraded (a : Ideal R) : Type u :=
  reesAlgebra a ⧸ a.map (algebraMap R (reesAlgebra a))

 

theorem acmp_initial (a : Ideal R) [IsNoetherianRing (acmpGraded a)] (J : Ideal R) :
    ∃ S : Finset { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 },
      ∀ n x, x ∈ J → x ∈ a ^ n → ∃ c : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → R,
        (∀ s, c s ∈ a ^ (n - s.1.1)) ∧ x - ∑ s ∈ S, c s * s.1.2 ∈ a ^ (n + 1) := by
  classical
  let mo : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → reesAlgebra a := fun p =>
    ⟨monomial p.1.1 p.1.2, reesAlgebra.monomial_mem.mpr p.2.2⟩
  let h : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → acmpGraded a := fun p =>
    Ideal.Quotient.mk _ (mo p)
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range h)).mp
    (IsNoetherian.noetherian (Submodule.span (acmpGraded a) (Set.range h)))
  rw [← Set.image_univ] at hT
  obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.mp hT
  refine ⟨S, fun n x hxJ hxn => ?_⟩
  have h1 : h ⟨(n, x), hxJ, hxn⟩ ∈ Submodule.span (acmpGraded a) (h '' (S : Set _)) := by
    rw [← Finset.coe_image, ← hspan]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp h1
  choose r hr using fun s => Ideal.Quotient.mk_surjective (c s)
  have h2 : (⟨monomial n x, reesAlgebra.monomial_mem.mpr hxn⟩ : reesAlgebra a) -
      ∑ s ∈ S, r s * mo s ∈ a.map (algebraMap R (reesAlgebra a)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
    refine hc.symm.trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_mul, hr, smul_eq_mul]
  have h3 := (mem_map_algebraMap_reesAlgebra_iff _).mp h2 n
  refine ⟨fun s => if s.1.1 ≤ n then (r s).1.coeff (n - s.1.1) else 0, fun s => ?_, ?_⟩
  · by_cases hs : s.1.1 ≤ n
    · simp only [hs, ite_true]
      exact (mem_reesAlgebra_iff a _).mp (r s).2 _
    · simp only [hs, ite_false]
      exact zero_mem _
  · have h4 : ((⟨monomial n x, reesAlgebra.monomial_mem.mpr hxn⟩ : reesAlgebra a) -
        ∑ s ∈ S, r s * mo s).1 = monomial n x - ∑ s ∈ S, (r s).1 * monomial s.1.1 s.1.2 := by
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [h4, coeff_sub, coeff_monomial_same, finsetSum_coeff] at h3
    convert h3 using 3 with s _
    by_cases hs : s.1.1 ≤ n
    · simp only [hs, ite_true]
      conv_rhs => rw [← Nat.sub_add_cancel hs]
      rw [coeff_mul_monomial]
    · simp only [hs, ite_false, zero_mul]
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', ite_eq_right hs]

 

@[book "lem:acmp-graded"]
theorem acmp_graded (a : Ideal R) [IsAdicComplete a R] [IsNoetherianRing (acmpGraded a)] :
    IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  obtain ⟨S, hS⟩ := acmp_initial a J
  suffices h : J = Ideal.span ((S.image fun s => s.1.2 : Finset R) : Set R) from ⟨_, h.symm⟩
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr ?_)
  swap
  · intro y hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
    exact s.2.1
  choose c hc1 hc2 using fun n (y : { y : R // y ∈ J ∧ y ∈ a ^ n }) => hS n y.1 y.2.1 y.2.2
  let rem : ∀ n, { y : R // y ∈ J ∧ y ∈ a ^ n } := fun n =>
    Nat.rec (motive := fun n => { y : R // y ∈ J ∧ y ∈ a ^ n }) ⟨x, hx, by simp⟩
      (fun n y => ⟨y.1 - ∑ s ∈ S, c n y s * s.1.2,
        J.sub_mem y.2.1 (J.sum_mem fun s _ => J.mul_mem_left _ s.2.1), hc2 n y⟩) n
  let C : ℕ → { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → R := fun n s =>
    ∑ k ∈ Finset.range n, c k (rem k) s
  have hrem : ∀ n, (rem n).1 = x - ∑ s ∈ S, C n s * s.1.2 := by
    intro n
    induction n with
    | zero => simp [rem, C]
    | succ n ih =>
      have h1 : (rem (n + 1)).1 = (rem n).1 - ∑ s ∈ S, c n (rem n) s * s.1.2 := rfl
      rw [h1, ih, sub_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [C]
      rw [Finset.sum_range_succ, add_mul]
  let D := S.sup fun s => s.1.1
  have hlim : ∀ s ∈ S, ∃ L, ∀ n, C (n + D) s - L ∈ a ^ n := by
    intro s hs
    have hcau : AdicCompletion.IsAdicCauchy a R fun n => C (n + D) s := by
      rw [AdicCompletion.isAdicCauchy_iff]
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have h1 : C (n + 1 + D) s = C (n + D) s + c (n + D) (rem (n + D)) s := by
        rw [Nat.add_right_comm]
        exact Finset.sum_range_succ _ _
      rw [h1, sub_add_cancel_left]
      have h2 : s.1.1 ≤ D := Finset.le_sup (f := fun s => s.1.1) hs
      exact neg_mem (Ideal.pow_le_pow_right (by lia) (hc1 (n + D) (rem (n + D)) s))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := a) (M := R) inferInstance hcau
    refine ⟨L, fun n => ?_⟩
    have h1 := SModEq.sub_mem.mp (hL n)
    rwa [smul_eq_mul, Ideal.mul_top] at h1
  choose! L hL using hlim
  have hxL : x - ∑ s ∈ S, L s * s.1.2 = 0 := by
    refine IsHausdorff.haus (I := a) (M := R) inferInstance _ fun n => ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 : x - ∑ s ∈ S, L s * s.1.2 =
        (rem (n + D)).1 + ∑ s ∈ S, (C (n + D) s - L s) * s.1.2 := by
      rw [hrem]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h1]
    exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right n D) (rem (n + D)).2.2)
      (Ideal.sum_mem _ fun s hs => Ideal.mul_mem_right _ _ (hL s hs n))
  rw [sub_eq_zero.mp hxL]
  exact Ideal.sum_mem _ fun s hs => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))

 
@[book "thm:acmp-noetherian"]
theorem acmp_noetherian (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (AdicCompletion I A) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have h1 := AdicCompletion.isAdicComplete_self I hI
  have h2 : IsNoetherianRing
      (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A))) := by
    refine isNoetherianRing_of_ringEquiv (A ⧸ I) (RingEquiv.symm ?_)
    exact (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I))
  have h3 := isNoetherianRing_reesAlgebra_quotient
    (I := I.map (algebraMap A (AdicCompletion I A))) (hI.map _)
  exact acmp_graded (I.map (algebraMap A (AdicCompletion I A)))

 

@[book "cor:acmp-power-series"]
theorem acmp_power_series_noetherian :
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (σ : Type v) [Finite σ],
      IsNoetherianRing (MvPowerSeries σ A)) ∧
      (∀ (k : Type u) [Field k] (σ : Type v) [Finite σ], IsNoetherianRing (MvPowerSeries σ k)) ∧
      ∀ (p : ℕ) [Fact p.Prime], IsNoetherianRing ℤ_[p] :=
  ⟨fun _ _ _ _ _ => inferInstance, fun _ _ _ _ => inferInstance, fun _ _ => inferInstance⟩

end Noetherian

 

section Krull

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

 

@[book "thm:acmp-krull-intersection"]
theorem acmp_krull_intersection (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    (I • (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⨅ n : ℕ, I ^ n • ⊤ ∧
      (∃ r ∈ I, ∀ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M), (1 - r) • x = 0) ∧
      ∀ x, x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) ↔ ∃ a ∈ I, (1 - a) • x = 0) ∧
    ((I ≤ Ring.jacobson A → (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⊥) ∧
      (IsLocalRing A → I ≠ ⊤ → (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⊥)) ∧
    (IsDomain A → I ≠ ⊤ → ⨅ n : ℕ, I ^ n = ⊥) := by
  have h1 : I • (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⨅ n : ℕ, I ^ n • ⊤ := by
    refine le_antisymm Submodule.smul_le_right fun x hx => ?_
    obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hx
    rw [← hr]
    exact Submodule.smul_mem_smul r.2 hx
  refine ⟨⟨h1, ?_, fun x => ?_⟩, ⟨I.iInf_pow_smul_eq_bot_of_le_jacobson,
    fun _ => I.iInf_pow_smul_eq_bot_of_isLocalRing⟩, fun _ => I.iInf_pow_eq_bot_of_isDomain⟩
  · obtain ⟨r, hr, hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I
      (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) (IsNoetherian.noetherian _) h1.ge
    exact ⟨r, hr, fun x hx => by rw [sub_smul, one_smul, hr' x hx, sub_self]⟩
  · rw [I.mem_iInf_smul_pow_eq_bot_iff x]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, r.2, by rw [sub_smul, one_smul, hr, sub_self]⟩
    · rintro ⟨r, hr, h⟩
      rw [sub_smul, one_smul, sub_eq_zero] at h
      exact ⟨⟨r, hr⟩, h.symm⟩

variable [IsLocalRing A]

open IsLocalRing in
 

theorem acmp_embeds_aux {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (N : Submodule A M) (x : M) (hx : ∀ n : ℕ, x ∈ N ⊔ maximalIdeal A ^ n • ⊤) : x ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mem_bot A,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ N) (maximalIdeal A)
      (maximalIdeal.isMaximal A).ne_top, Submodule.mem_iInf]
  intro n
  have h1 := Submodule.mem_map_of_mem (f := N.mkQ) (hx n)
  rwa [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
    Submodule.mkQ_map_self, bot_sup_eq] at h1

open IsLocalRing in
 

@[book "cor:acmp-embeds"]
theorem acmp_embeds :
    ((∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M],
        Function.Injective (AdicCompletion.of (maximalIdeal A) M)) ∧
      Function.Injective (algebraMap A (AdicCompletion (maximalIdeal A) A))) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] (N : Submodule A M),
      ⨅ n : ℕ, N ⊔ maximalIdeal A ^ n • ⊤ = N) ∧
    ∀ J : Ideal A, (J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).under A = J := by
  refine ⟨⟨fun M _ _ _ => AdicCompletion.of_injective _ M, AdicCompletion.of_injective _ A⟩,
    fun M _ _ _ N => ?_, fun J => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (le_iInf fun n => le_sup_left)
    exact acmp_embeds_aux N x fun n => (Submodule.mem_iInf _).mp hx n
  · refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
    refine acmp_embeds_aux J x fun n => ?_
    have h1 := Ideal.mem_map_of_mem (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom
      (Ideal.mem_comap.mp hx)
    rw [Ideal.map_map] at h1
    have h2 : (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom.comp
        (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
          Ideal.Quotient.mk (maximalIdeal A ^ n) :=
      RingHom.ext fun y => AdicCompletion.evalₐ_of _ n y
    rw [h2] at h1
    have h3 : Ideal.Quotient.mk (maximalIdeal A ^ n) x ∈
        J.map (Ideal.Quotient.mk (maximalIdeal A ^ n)) := by
      rw [← h2]
      rw [← h2] at h1
      exact h1
    rw [smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_quotient_iff_mem_sup.mp h3

end Krull

 

section Hensel

variable {A : Type u} [CommRing A]

open IsLocalRing

 

theorem acmp_newton [IsLocalRing A] (f : A[X]) (a : A) (h : f.eval a ∈ maximalIdeal A)
    (h' : f.derivative.eval a ∉ maximalIdeal A) (n : ℕ) :
    (∃ b, a - b ∈ maximalIdeal A ∧ f.eval b ∈ maximalIdeal A ^ n) ∧
      ∀ b b', a - b ∈ maximalIdeal A → f.eval b ∈ maximalIdeal A ^ n →
        a - b' ∈ maximalIdeal A → f.eval b' ∈ maximalIdeal A ^ n →
          b - b' ∈ maximalIdeal A ^ n := by
  have hnil : ∀ x ∈ maximalIdeal A, IsNilpotent (Ideal.Quotient.mk (maximalIdeal A ^ n) x) :=
    fun x hx => ⟨n, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)⟩
  have hev : ∀ (g : A[X]) (x : A), aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) x) g =
      Ideal.Quotient.mk (maximalIdeal A ^ n) (g.eval x) :=
    fun g x => aeval_algebraMap_apply_eq_algebraMap_eval x g
  have h1 : IsNilpotent (aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) a) f) := by
    rw [hev]
    exact hnil _ h
  have h2 : IsUnit (aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) a) f.derivative) := by
    rw [hev]
    exact (notMem_maximalIdeal.mp h').map _
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero h1 h2
  have huniq : ∀ b, a - b ∈ maximalIdeal A → f.eval b ∈ maximalIdeal A ^ n →
      Ideal.Quotient.mk (maximalIdeal A ^ n) b = r := fun b hb hb' => hr3 _ ⟨by
    rw [← map_sub]
    exact hnil _ hb, by
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb'⟩
  refine ⟨?_, fun b b' hb hfb hb' hfb' =>
    Ideal.Quotient.eq.mp ((huniq b hb hfb).trans (huniq b' hb' hfb').symm)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨a, by simp, by simp⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hev] at hr2
    refine ⟨b, ?_, Ideal.Quotient.eq_zero_iff_mem.mp hr2⟩
    obtain ⟨k, hk⟩ := hr1
    rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    exact (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem k
      (Ideal.pow_le_self hn.ne' hk)

 

@[book "prop:acmp-hensel"]
theorem acmp_hensel [AcmpCompleteLocalRing A] (f : A[X]) (a : A)
    (h : f.eval a ∈ maximalIdeal A) (h' : f.derivative.eval a ∉ maximalIdeal A) :
    ∃! b, f.eval b = 0 ∧ b - a ∈ maximalIdeal A := by
  have hcomp : IsAdicComplete (maximalIdeal A) A := AcmpCompleteLocalRing.complete
  have hzero : ∀ x : A, (∀ n : ℕ, x ∈ maximalIdeal A ^ n) → x = 0 := fun x hx =>
    IsHausdorff.haus (I := maximalIdeal A) (M := A) inferInstance x fun n => by
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      exact hx n
  choose s hs1 hs2 using fun n => (acmp_newton f a h h' n).1
  have hcau : AdicCompletion.IsAdicCauchy (maximalIdeal A) A s := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact (acmp_newton f a h h' n).2 _ _ (hs1 n) (hs2 n) (hs1 (n + 1))
      (Ideal.pow_le_pow_right n.le_succ (hs2 (n + 1)))
  obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := maximalIdeal A) (M := A) inferInstance hcau
  have hb' : ∀ n, s n - b ∈ maximalIdeal A ^ n := fun n => by
    have h1 := SModEq.sub_mem.mp (hb n)
    rwa [smul_eq_mul, Ideal.mul_top] at h1
  refine ⟨b, ⟨hzero _ fun n => ?_, ?_⟩, fun b' hb0 => ?_⟩
  · have h1 : f.eval (s n) - f.eval b ∈ maximalIdeal A ^ n :=
      Ideal.mem_of_dvd _ (sub_dvd_eval_sub (s n) b f) (hb' n)
    simpa using sub_mem (hs2 n) h1
  · have h1 := hb' 1
    rw [pow_one] at h1
    have h2 := neg_mem (add_mem (hs1 1) h1)
    rwa [sub_add_sub_cancel, neg_sub] at h2
  · refine sub_eq_zero.mp (hzero _ fun n => (acmp_newton f a h h' n).2 _ _ ?_ ?_ ?_ ?_)
    · rw [← neg_sub]
      exact neg_mem hb0.2
    · rw [hb0.1]
      exact zero_mem _
    · have h1 := hb' 1
      rw [pow_one] at h1
      simpa using add_mem (hs1 1) h1
    · have h1 : f.eval (s n) - f.eval b ∈ maximalIdeal A ^ n :=
        Ideal.mem_of_dvd _ (sub_dvd_eval_sub (s n) b f) (hb' n)
      simpa using sub_mem (hs2 n) h1

end Hensel

end Math3.A7
```
-/

/-!
## A7 Chapter 9: Hilbert-Samuel functions and the dimension theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch09HilbertSamuel.lean) · 33 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 9 of A7 Commutative Algebra. A graded ring is Mathlib's `GradedRing` for a
family of additive subgroups with index in `ℕ`. The associated graded ring of an ideal is a quotient
of the Rees algebra, as in Chapter 8. A length is `Module.length`, as a natural number. A
Hilbert-Samuel polynomial has rational coefficients. Its degree is an element of `WithBot ℕ`, and
the zero polynomial has the degree `⊥`.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.Topology.Algebra.Order.Polynomial
import Math3.A7.Ch07PrincipalIdealTheorem
import Math3.A7.Ch08Completion

 

namespace Math3.A7

open Polynomial

universe u v w

 

 
def HsamEventually (h : ℕ → ℚ) (P : ℚ[X]) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, h n = P.eval (n : ℚ)

theorem hsam_eventually_unique {h : ℕ → ℚ} {P Q : ℚ[X]} (hP : HsamEventually h P)
    (hQ : HsamEventually h Q) : P = Q := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  refine Polynomial.eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_
    ((Set.Ici_infinite (max a b)).image (Nat.cast_injective (R := ℚ)).injOn))
  rintro _ ⟨n, hn, rfl⟩
  have hn' : max a b ≤ n := hn
  exact (ha n (le_of_max_le_left hn')).symm.trans (hb n (le_of_max_le_right hn'))

theorem hsam_leadingCoeff_nonneg {P : ℚ[X]} (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ)) :
    0 ≤ P.leadingCoeff := by
  obtain ⟨n₀, h⟩ := h
  by_contra hc
  push Not at hc
  have hP : 0 < (-P).leadingCoeff := by rw [leadingCoeff_neg]; linarith
  have key : ∃ n : ℕ, n₀ ≤ n ∧ 0 < (-P).eval (n : ℚ) := by
    rcases eq_or_ne ((-P).natDegree) 0 with h0 | h0
    · refine ⟨n₀, le_rfl, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, eval_C]
      rwa [leadingCoeff, h0] at hP
    · have ht := ((-P).tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)) hP.le).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))
      obtain ⟨n, hn⟩ :=
        ((ht.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop n₀)).exists
      exact ⟨n, hn.2, hn.1⟩
  obtain ⟨n, hn, hn'⟩ := key
  have := h n hn
  rw [eval_neg] at hn'
  linarith

theorem hsam_coeff_nonneg {P : ℚ[X]} {d : ℕ} (hd : P.degree ≤ d)
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ)) : 0 ≤ P.coeff d := by
  rcases (natDegree_le_of_degree_le hd).eq_or_lt with h1 | h1
  · rw [← h1]
    exact hsam_leadingCoeff_nonneg h
  · rw [coeff_eq_zero_of_natDegree_lt h1]

theorem hsam_degree_le {P Q : ℚ[X]}
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ) ∧ P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) :
    P.degree ≤ Q.degree := by
  obtain ⟨n₀, h⟩ := h
  by_contra hc
  push Not at hc
  have h1 := hsam_leadingCoeff_nonneg ⟨n₀, fun n hn => (h n hn).1⟩
  have h2 : 0 ≤ (Q - P).leadingCoeff := hsam_leadingCoeff_nonneg ⟨n₀, fun n hn => by
    rw [eval_sub]; linarith [(h n hn).2]⟩
  rw [leadingCoeff_sub_of_degree_lt' hc] at h2
  have h3 : P.leadingCoeff = 0 := by linarith
  rw [leadingCoeff_eq_zero] at h3
  rw [h3, degree_zero] at hc
  exact not_lt_bot hc

theorem hsam_shift {P : ℚ[X]} (hP : P ≠ 0) (c : ℚ) :
    (P - P.comp (X - C c)).degree < P.degree := by
  have h1 : (P.comp (X - C c)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have h2 : (P.comp (X - C c)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; exact one_ne_zero), leadingCoeff_X_sub_C,
      one_pow, mul_one]
  have h3 : P.comp (X - C c) ≠ 0 := by
    rw [← leadingCoeff_ne_zero, h2]
    exact leadingCoeff_ne_zero.mpr hP
  exact degree_sub_lt_left (by rw [degree_eq_natDegree hP, degree_eq_natDegree h3, h1]) hP h2.symm

theorem hsam_antidifference (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ P : ℚ[X], P.natDegree = p.natDegree + 1 ∧
      ∀ x : ℚ, P.eval (x + 1) - P.eval x = p.eval x := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
    C (p.coeff k / (k + 1 : ℚ)) * Polynomial.bernoulli (k + 1), ?_, fun x => ?_⟩
  · refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Finset.mem_range] at hk
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_bernoulli, ite_eq_right (by omega)]
    · rw [finsetSum_coeff, Finset.sum_eq_single p.natDegree]
      · rw [coeff_C_mul, coeff_bernoulli, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_self]
        have h2 : (p.natDegree + 1 : ℚ) ≠ 0 := by positivity
        simpa using ⟨hp, h2⟩
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [coeff_C_mul, coeff_bernoulli, ite_eq_right (by omega), mul_zero]
      · intro h
        exact absurd (Finset.self_mem_range_succ _) h
  · rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C]
    rw [add_comm x 1, bernoulli_eval_one_add]
    have h2 : (k + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

 

@[book "lem:hsam-difference"]
theorem hsam_difference (h : ℕ → ℤ) (p : ℚ[X])
    (hp : HsamEventually (fun n => (h (n + 1) - h n : ℤ)) p) :
    ∃ P : ℚ[X], HsamEventually (fun n => h n) P ∧
      (p ≠ 0 → P.degree = p.degree + 1) ∧ (p = 0 → P.degree ≤ 0) := by
  obtain ⟨n₀, hn₀⟩ := hp
  obtain ⟨Q, hQ, hQd⟩ : ∃ Q : ℚ[X], (∀ x : ℚ, Q.eval (x + 1) - Q.eval x = p.eval x) ∧
      ∀ c : ℚ, (p ≠ 0 → (Q + C c).degree = p.degree + 1) ∧ (p = 0 → (Q + C c).degree ≤ 0) := by
    rcases eq_or_ne p 0 with rfl | h0
    · exact ⟨0, by simp, fun c => ⟨fun h => absurd rfl h, fun _ => by
        rw [zero_add]; exact degree_C_le⟩⟩
    · obtain ⟨Q, h1, h2⟩ := hsam_antidifference p h0
      refine ⟨Q, h2, fun c => ⟨fun _ => ?_, fun h => absurd h h0⟩⟩
      have h3 : (Q + C c).natDegree = p.natDegree + 1 := by rw [natDegree_add_C, h1]
      have h4 : Q + C c ≠ 0 := by
        intro h
        rw [h, natDegree_zero] at h3
        omega
      rw [degree_eq_natDegree h4, h3, degree_eq_natDegree h0]
      rfl
  refine ⟨Q + C (h n₀ - Q.eval (n₀ : ℚ)), ⟨n₀, fun n hn => ?_⟩, hQd _⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := hn₀ n hn
    have h2 := hQ n
    simp only [eval_add, eval_C] at ih ⊢
    push_cast at h1 ⊢
    linarith

theorem hsam_series_eventually {H : ℕ → ℕ} {r : ℕ} {N : ℤ[X]}
    (h : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) = (N : PowerSeries ℤ)) :
    HsamEventually (fun n => H n) (hilbertPoly (N.map (Int.castRingHom ℚ)) r) := by
  have h1 := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h
  have h2 : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk (fun n => (H n : ℤ))) =
      PowerSeries.mk (fun n => (H n : ℚ)) := by
    ext n
    simp
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, h2, ← Polynomial.polynomial_map_coe,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h1
  have h3 : PowerSeries.mk (fun n => (H n : ℚ)) =
      (N.map (Int.castRingHom ℚ) : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ r).val := by
    rw [← h1, mul_comm, ← mul_assoc, (PowerSeries.invOneSubPow ℚ r).val_inv, one_mul]
  refine ⟨(N.map (Int.castRingHom ℚ)).natDegree + 1, fun n hn => ?_⟩
  rw [← coeff_mul_invOneSubPow_eq_hilbertPoly_eval r (Nat.lt_of_succ_le hn), ← h3,
    PowerSeries.coeff_mk]

theorem hsam_hilbertPoly_natDegree (p : ℚ[X]) (d : ℕ) : (hilbertPoly p (d + 1)).natDegree ≤ d := by
  rw [hilbertPoly_succ]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_smul_le _ _).trans (natDegree_preHilbertPoly ℚ d i).le

theorem hsam_hilbertPoly_coeff (p : ℚ[X]) (d : ℕ) :
    (hilbertPoly p (d + 1)).coeff d = p.eval 1 / (d.factorial : ℚ) := by
  rw [hilbertPoly_succ, finsetSum_coeff, eval_eq_sum, Polynomial.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_preHilbertPoly_self, one_pow, mul_one, smul_eq_mul,
    div_eq_mul_inv]

 

 
abbrev HsamFamily {B : Type u} [CommRing B] {M : ℕ → Type v} [∀ n, AddCommGroup (M n)]
    [∀ n, Module B (M n)] {r : ℕ} (x : Fin r → ∀ n, M n →ₗ[B] M (n + 1)) : Type v :=
  { N : ∀ n, Submodule B (M n) // ∀ i n, (N n).map (x i n) ≤ N (n + 1) }

theorem hsam_exact_sum {K M M' C : ℕ∞} (hM : M ≠ ⊤) (hM' : M' ≠ ⊤) {R : ℕ∞}
    (h1 : M = K + R) (h2 : M' = R + C) :
    (M'.toNat : ℤ) - M.toNat = C.toNat - K.toNat := by
  subst h1 h2
  have hK : K ≠ ⊤ := fun h => hM (by rw [h, top_add])
  have hR : R ≠ ⊤ := fun h => hM (by rw [h, add_top])
  have hC : C ≠ ⊤ := fun h => hM' (by rw [h, add_top])
  rw [ENat.toNat_add hK hR, ENat.toNat_add hR hC]
  push_cast
  ring

 
def hsamRange {B : Type u} [CommRing B] {M : ℕ → Type v} [∀ n, AddCommGroup (M n)]
    [∀ n, Module B (M n)] (y : ∀ n, M n →ₗ[B] M (n + 1)) : ∀ n, Submodule B (M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (y n)

theorem hsam_family {B : Type u} [CommRing B] (r : ℕ) :
    ∀ (M : ℕ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
      (x : Fin r → ∀ n, M n →ₗ[B] M (n + 1))
      (_ : ∀ i j n m, x i (n + 1) (x j n m) = x j (n + 1) (x i n m))
      (_ : ∀ n, Module.length B (M n) ≠ ⊤) (_ : WellFoundedGT (HsamFamily x)),
      ∃ N : ℤ[X], (1 - PowerSeries.X) ^ r *
        PowerSeries.mk (fun n => ((Module.length B (M n)).toNat : ℤ)) = (N : PowerSeries ℤ) := by
  induction r with
  | zero =>
    intro M _ _ x _ _ hw
    let f : ℕ →o HsamFamily x :=
      { toFun := fun m => ⟨fun n => if n ≤ m then ⊤ else ⊥, fun i => i.elim0⟩
        monotone' := fun a b hab n => by
          change (if n ≤ a then ⊤ else ⊥) ≤ (if n ≤ b then ⊤ else ⊥)
          by_cases h : n ≤ a
          · rw [ite_eq_left h, ite_eq_left (h.trans hab)]
          · rw [ite_eq_right h]
            exact bot_le }
    obtain ⟨m, hm⟩ := WellFoundedGT.monotone_chain_condition f
    have h0 : ∀ n, m < n → Module.length B (M n) = 0 := by
      intro n hn
      have h1 := congrFun (congrArg Subtype.val (hm n hn.le)) n
      change (if n ≤ m then ⊤ else ⊥) = (if n ≤ n then ⊤ else ⊥) at h1
      rw [ite_eq_right (by omega), ite_eq_left le_rfl] at h1
      rw [Module.length_eq_zero_iff]
      exact (Submodule.subsingleton_iff B).mp (subsingleton_of_bot_eq_top h1)
    refine ⟨PowerSeries.trunc (m + 1)
      (PowerSeries.mk fun n => ((Module.length B (M n)).toNat : ℤ)), ?_⟩
    ext n
    rw [pow_zero, one_mul, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    split_ifs with h
    · rfl
    · rw [h0 n (by omega)]
      rfl
  | succ r ih =>
    intro M _ _ x hc hf hw
    let y : ∀ n, M n →ₗ[B] M (n + 1) := x (Fin.last r)
    let K : ∀ n, Submodule B (M n) := fun n => LinearMap.ker (y n)
    let D : ∀ n, Submodule B (M n) := hsamRange y
    have hK : ∀ (i : Fin r) n, ∀ m ∈ K n, x i.castSucc n m ∈ K (n + 1) := by
      intro i n m hm
      have hm' : x (Fin.last r) n m = 0 := hm
      change x (Fin.last r) (n + 1) (x i.castSucc n m) = 0
      rw [hc, hm', map_zero]
    have hD : ∀ (i : Fin r) n, D n ≤ (D (n + 1)).comap (x i.castSucc n) := by
      intro i n
      cases n with
      | zero => exact bot_le
      | succ n =>
        rintro _ ⟨m, rfl⟩
        exact ⟨x i.castSucc n m, hc _ _ _ _⟩
    let xK : Fin r → ∀ n, K n →ₗ[B] K (n + 1) := fun i n => (x i.castSucc n).restrict (hK i n)
    let xC : Fin r → ∀ n, (M n ⧸ D n) →ₗ[B] (M (n + 1) ⧸ D (n + 1)) := fun i n =>
      (D n).mapQ (D (n + 1)) (x i.castSucc n) (hD i n)
    have hKf : ∀ n, Module.length B (K n) ≠ ⊤ := fun n => ne_top_of_le_ne_top (hf n)
      (Module.length_le_of_injective (K n).subtype (Submodule.subtype_injective _))
    have hCf : ∀ n, Module.length B (M n ⧸ D n) ≠ ⊤ := fun n => ne_top_of_le_ne_top (hf n)
      (Module.length_le_of_surjective (D n).mkQ (Submodule.mkQ_surjective _))
    obtain ⟨NK, hNK⟩ := ih (fun n => K n) xK
      (fun i j n m => Subtype.ext (hc i.castSucc j.castSucc n m)) hKf (by
        let g : HsamFamily xK → HsamFamily x := fun N =>
          ⟨fun n => (N.1 n).map (K n).subtype, by
            intro i n
            rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have : x (Fin.last r) n (m : M n) = 0 := m.2
              change x (Fin.last r) n (m : M n) ∈ _
              rw [this]
              exact Submodule.zero_mem _
            · exact ⟨xK j n m, N.2 j n ⟨m, hm, rfl⟩, rfl⟩⟩
        have hg : Monotone g := fun N N' h n => Submodule.map_mono (h n)
        have hi : Function.Injective g := fun N N' h => Subtype.ext (funext fun n =>
          Submodule.map_injective_of_injective (Submodule.subtype_injective _)
            (congrFun (congrArg Subtype.val h) n))
        exact (hg.strictMono_of_injective hi).wellFoundedGT)
    obtain ⟨NC, hNC⟩ := ih (fun n => M n ⧸ D n) xC
      (fun i j n m => by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
        exact congrArg (D (n + 1 + 1)).mkQ (hc i.castSucc j.castSucc n m)) hCf (by
        let g : HsamFamily xC → HsamFamily x := fun N =>
          ⟨fun n => (N.1 n).comap (D n).mkQ, by
            intro i n
            rintro _ ⟨m, hm, rfl⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have : (D (n + 1)).mkQ (x (Fin.last r) n m) = 0 :=
                (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
              change (D (n + 1)).mkQ (x (Fin.last r) n m) ∈ N.1 (n + 1)
              rw [this]
              exact Submodule.zero_mem _
            · exact N.2 j n ⟨(D n).mkQ m, hm, rfl⟩⟩
        have hg : Monotone g := fun N N' h n => Submodule.comap_mono (h n)
        have hi : Function.Injective g := fun N N' h => Subtype.ext (funext fun n =>
          Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective _)
            (congrFun (congrArg Subtype.val h) n))
        exact (hg.strictMono_of_injective hi).wellFoundedGT)
    refine ⟨NC - X * NK, ?_⟩
    have key : (1 - PowerSeries.X) * PowerSeries.mk
        (fun n => ((Module.length B (M n)).toNat : ℤ)) =
        PowerSeries.mk (fun n => ((Module.length B (M n ⧸ D n)).toNat : ℤ)) -
          PowerSeries.X * PowerSeries.mk (fun n => ((Module.length B (K n)).toNat : ℤ)) := by
      ext n
      rw [sub_mul, one_mul, map_sub, map_sub]
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, ((D 0).quotEquivOfEqBot rfl).length_eq]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        refine hsam_exact_sum (hf n) (hf (n + 1)) (R := Module.length B (LinearMap.range (y n)))
          ?_ ?_
        · exact Module.length_eq_add_of_exact (K n).subtype (y n).rangeRestrict
            (Submodule.subtype_injective _) (y n).surjective_rangeRestrict
            (by
              intro m
              rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]
              simp [K])
        · exact Module.length_eq_add_of_exact (LinearMap.range (y n)).subtype
            (LinearMap.range (y n)).mkQ (Submodule.subtype_injective _)
            (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    rw [pow_succ, mul_assoc, key, mul_sub, hNC, mul_left_comm, hNK, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_X]

 

section Component

variable {M : Type v} [AddCommGroup M] (ℳ : ℕ → AddSubgroup M) [DirectSum.Decomposition ℳ]

 
def hsamComp (n : ℕ) : M →+ M where
  toFun m := (DirectSum.decompose ℳ m n : M)
  map_zero' := by simp
  map_add' a b := by simp

theorem hsam_comp_mem (n : ℕ) (m : M) : hsamComp ℳ n m ∈ ℳ n :=
  (DirectSum.decompose ℳ m n).2

theorem hsam_comp_same {n : ℕ} {m : M} (hm : m ∈ ℳ n) : hsamComp ℳ n m = m :=
  DirectSum.decompose_of_mem_same ℳ hm

theorem hsam_comp_ne {n k : ℕ} {m : M} (hm : m ∈ ℳ n) (h : n ≠ k) : hsamComp ℳ k m = 0 :=
  DirectSum.decompose_of_mem_ne ℳ hm h

end Component

section Graded

 

@[book "def:hsam-graded-ring"]
abbrev HsamGradedRing {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) : Type u :=
  GradedRing 𝒜

variable {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) [GradedRing 𝒜]

 

def HsamGeneratedInDegreeOne : Prop :=
  Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (𝒜 1 : Set S) = ⊤

 

@[book "def:hsam-graded-module"]
class HsamGradedModule {M : Type v} [AddCommGroup M] [Module S M] (ℳ : ℕ → AddSubgroup M) extends
  DirectSum.Decomposition ℳ, SetLike.GradedSMul 𝒜 ℳ

 

@[book "def:hsam-homogeneous"]
abbrev HsamHomogeneous (I : Ideal S) : Prop :=
  I.IsHomogeneous 𝒜

variable {M : Type v} [AddCommGroup M] [Module S M] (ℳ : ℕ → AddSubgroup M) [HsamGradedModule 𝒜 ℳ]

 
def hsamPiece (n : ℕ) : Submodule (SetLike.GradeZero.subring 𝒜) M where
  carrier := ℳ n
  zero_mem' := (ℳ n).zero_mem
  add_mem' := (ℳ n).add_mem
  smul_mem' c m hm := by
    have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) c.2 hm
    rwa [zero_vadd] at h

omit [GradedRing 𝒜] in
theorem hsam_comp_smul {j : ℕ} {s : S} (hs : s ∈ 𝒜 j) (k : ℕ) (m : M) :
    hsamComp ℳ k (s • m) = if j ≤ k then s • hsamComp ℳ (k - j) m else 0 := by
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i m =>
    have h : s • (m : M) ∈ ℳ (j + i) := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hs m.2
    split_ifs with hk
    · by_cases hi : i = k - j
      · rw [hsam_comp_same ℳ (hi ▸ m.2 : (m : M) ∈ ℳ (k - j)),
          hsam_comp_same ℳ (show s • (m : M) ∈ ℳ k from by
            rwa [show k = j + i by omega])]
      · rw [hsam_comp_ne ℳ h (by omega), hsam_comp_ne ℳ m.2 hi, smul_zero]
    · exact hsam_comp_ne ℳ h (by omega)
  | add a b ha hb =>
    rw [smul_add, map_add, ha, hb, map_add]
    split_ifs
    · rw [smul_add]
    · rw [add_zero]

theorem hsam_piece_noetherian [IsNoetherian S M] (n : ℕ) :
    IsNoetherian (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) := by
  let P := hsamPiece 𝒜 ℳ n
  let g : Submodule (SetLike.GradeZero.subring 𝒜) P → Submodule S M := fun L =>
    { carrier := {m | (∀ k < n, hsamComp ℳ k m = 0) ∧ hsamComp ℳ n m ∈ L.map P.subtype}
      zero_mem' := ⟨fun k _ => map_zero _, by rw [map_zero]; exact zero_mem _⟩
      add_mem' := fun {a b} ha hb => ⟨fun k hk => by
        rw [map_add, ha.1 k hk, hb.1 k hk, add_zero], by
        rw [map_add]; exact add_mem ha.2 hb.2⟩
      smul_mem' := fun s m hm => by
        induction s using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero =>
          rw [zero_smul]
          exact ⟨fun k _ => map_zero _, by rw [map_zero]; exact zero_mem _⟩
        | @homogeneous j s =>
          constructor
          · intro k hk
            rw [hsam_comp_smul 𝒜 ℳ s.2]
            split_ifs
            · rw [hm.1 _ (by omega), smul_zero]
            · rfl
          · rw [hsam_comp_smul 𝒜 ℳ s.2]
            split_ifs
            · rcases Nat.eq_zero_or_pos j with rfl | hj
              · exact Submodule.smul_mem _ (⟨s.1, s.2⟩ : SetLike.GradeZero.subring 𝒜) hm.2
              · rw [hm.1 _ (by omega), smul_zero]
                exact zero_mem _
            · exact zero_mem _
        | add a b ha hb =>
          rw [add_smul]
          exact ⟨fun k hk => by rw [map_add, ha.1 k hk, hb.1 k hk, add_zero], by
            rw [map_add]; exact add_mem ha.2 hb.2⟩ }
  have hmem : ∀ L (m : P), (m : M) ∈ g L ↔ m ∈ L := by
    intro L m
    have h1 : hsamComp ℳ n (m : M) = m := hsam_comp_same ℳ m.2
    constructor
    · rintro ⟨-, h⟩
      rw [h1] at h
      obtain ⟨m', h, h'⟩ := h
      rwa [← Subtype.ext h']
    · intro h
      refine ⟨fun k hk => hsam_comp_ne ℳ m.2 (by omega), ?_⟩
      rw [h1]
      exact ⟨m, h, rfl⟩
  have hg : Monotone g := fun L L' h m hm => ⟨hm.1, Submodule.map_mono h hm.2⟩
  have hi : Function.Injective g := fun L L' h => by
    ext m
    rw [← hmem, h, hmem]
  exact isNoetherian_iff.mpr (hg.strictMono_of_injective hi).wellFoundedGT

instance hsam_self : HsamGradedModule 𝒜 𝒜 where
  smul_mem := by
    intro _ _ _ _ ha hb
    exact SetLike.mul_mem_graded ha hb

theorem hsam_finiteType [IsNoetherianRing S] :
    Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S := by
  classical
  let s : Set S := {a | ∃ d, 0 < d ∧ a ∈ 𝒜 d}
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp
    (IsNoetherian.noetherian (Submodule.span S s))
  refine ⟨⟨T, ?_⟩⟩
  have key : ∀ n, ∀ a ∈ 𝒜 n, a ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (T : Set S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : SetLike.GradeZero.subring 𝒜)
      · have h1 : a ∈ Submodule.span S (T : Set S) := by
          rw [← hspan]
          exact Submodule.subset_span ⟨n, hn, ha⟩
        obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
        rw [← hsam_comp_same 𝒜 ha, ← hc, map_sum]
        refine Subalgebra.sum_mem _ fun t ht => ?_
        obtain ⟨d, hd, htd⟩ := hT ht
        rw [smul_eq_mul, mul_comm, ← smul_eq_mul, hsam_comp_smul 𝒜 𝒜 htd]
        split_ifs
        · exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ht)
            (ih (n - d) (by omega) _ (hsam_comp_mem 𝒜 _ _))
        · exact Subalgebra.zero_mem _
  rw [eq_top_iff]
  rintro a -
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact Subalgebra.zero_mem _
  | @homogeneous i a => exact key i a a.2
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

 

@[book "prop:hsam-graded-noetherian"]
theorem hsam_graded_noetherian :
    (IsNoetherianRing S ↔ IsNoetherianRing (SetLike.GradeZero.subring 𝒜) ∧
      Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S) ∧
    ∀ [IsNoetherianRing S] [Module.Finite S M] (n : ℕ),
      Module.Finite (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) := by
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun ⟨_, _⟩ =>
    Algebra.FiniteType.isNoetherianRing (SetLike.GradeZero.subring 𝒜) S⟩, fun n => ?_⟩
  · exact GradedRing.GradeZero.isNoetherianRing 𝒜
  · exact hsam_finiteType 𝒜
  · have := hsam_piece_noetherian 𝒜 ℳ n
    infer_instance

 

@[book "def:hsam-hilbert-function"]
noncomputable def hsamHilbert (n : ℕ) : ℕ :=
  (Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n)).toNat

 
noncomputable def hsamSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (hsamHilbert 𝒜 ℳ n : ℤ)

variable {r : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ 𝒜 1)

 
def hsamMul {s : S} (hs : s ∈ 𝒜 1) (n : ℕ) :
    hsamPiece 𝒜 ℳ n →ₗ[SetLike.GradeZero.subring 𝒜] hsamPiece 𝒜 ℳ (n + 1) where
  toFun m := ⟨s • (m : M), by
    have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hs m.2
    rwa [vadd_eq_add, add_comm] at h⟩
  map_add' a b := Subtype.ext (smul_add _ _ _)
  map_smul' c a := Subtype.ext (smul_comm s (c : S) (a : M))

theorem hsam_family_noetherian [IsNoetherian S M]
    (hgen : Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) = ⊤) :
    WellFoundedGT (HsamFamily fun i => hsamMul 𝒜 ℳ (hx i)) := by
  let g : HsamFamily (fun i => hsamMul 𝒜 ℳ (hx i)) → Submodule S M := fun N =>
    { carrier := {m | ∀ k, hsamComp ℳ k m ∈ (N.1 k).map (hsamPiece 𝒜 ℳ k).subtype}
      zero_mem' := fun k => by rw [map_zero]; exact zero_mem _
      add_mem' := fun {a b} ha hb k => by rw [map_add]; exact add_mem (ha k) (hb k)
      smul_mem' := fun s => by
        have hs : s ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) := by
          rw [hgen]; trivial
        induction hs using Algebra.adjoin_induction with
        | mem s hs =>
          obtain ⟨i, rfl⟩ := hs
          intro m hm k
          rw [hsam_comp_smul 𝒜 ℳ (hx i)]
          split_ifs with hk
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
            rw [Nat.add_sub_cancel]
            obtain ⟨m', h, h'⟩ := hm k
            rw [← h']
            exact ⟨hsamMul 𝒜 ℳ (hx i) k m', N.2 i k ⟨m', h, rfl⟩, rfl⟩
          · exact zero_mem _
        | algebraMap c =>
          intro m hm k
          have h := hsam_comp_smul 𝒜 ℳ c.2 k m
          rw [ite_eq_left (Nat.zero_le k), Nat.sub_zero] at h
          rw [algebraMap_smul]
          change hsamComp ℳ k ((c : S) • m) ∈ _
          rw [h]
          exact Submodule.smul_mem _ c (hm k)
        | add a b _ _ ha hb =>
          intro m hm k
          rw [add_smul, map_add]
          exact add_mem (ha hm k) (hb hm k)
        | mul a b _ _ ha hb =>
          intro m hm
          rw [mul_smul]
          exact ha (hb hm) }
  have hmem : ∀ N n (m : hsamPiece 𝒜 ℳ n), (m : M) ∈ g N ↔ m ∈ N.1 n := by
    intro N n m
    constructor
    · intro h
      have h1 := h n
      rw [hsam_comp_same ℳ m.2] at h1
      obtain ⟨m', h, h'⟩ := h1
      rwa [← Subtype.ext h']
    · intro h k
      by_cases hk : n = k
      · subst hk
        rw [hsam_comp_same ℳ m.2]
        exact ⟨m, h, rfl⟩
      · rw [hsam_comp_ne ℳ m.2 hk]
        exact zero_mem _
  have hg : Monotone g := fun L L' h m hm k => Submodule.map_mono (h k) (hm k)
  have hi : Function.Injective g := fun L L' h => by
    refine Subtype.ext (funext fun n => ?_)
    ext m
    rw [← hmem, h, hmem]
  exact (hg.strictMono_of_injective hi).wellFoundedGT

theorem hsam_cancel {H : ℕ → ℕ} (r : ℕ) (N : ℤ[X])
    (hN : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) = (N : PowerSeries ℤ))
    (h : hilbertPoly (N.map (Int.castRingHom ℚ)) r ≠ 0) :
    ∃ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 ∧
      (1 - PowerSeries.X) ^ c * PowerSeries.mk (fun n => (H n : ℤ)) = (g : PowerSeries ℤ) := by
  induction r generalizing N with
  | zero => exact absurd rfl h
  | succ r ih =>
    by_cases h0 : N.eval 1 = 0
    · obtain ⟨N', rfl⟩ := dvd_iff_isRoot.mpr h0
      have h1 : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) =
          ((-N' : ℤ[X]) : PowerSeries ℤ) := by
        have h2 : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
          intro h
          have := congrArg (PowerSeries.coeff 0) h
          simp at this
        refine mul_left_cancel₀ h2 ?_
        rw [← mul_assoc, ← pow_succ', hN]
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.C_1,
          Polynomial.coe_neg, Polynomial.coe_one]
        ring
      refine ih (-N') h1 ?_
      rwa [← hsam_eventually_unique (hsam_series_eventually hN) (hsam_series_eventually h1)]
    · exact ⟨r + 1, N, h0, hN⟩

 

@[book "thm:hsam-hilbert"]
theorem hsam_hilbert [IsArtinianRing (SetLike.GradeZero.subring 𝒜)] [Module.Finite S M]
    (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) = ⊤) :
    (∀ n, Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) ≠ ⊤) ∧
    (∃ N : ℤ[X], (1 - PowerSeries.X) ^ r * hsamSeries 𝒜 ℳ = (N : PowerSeries ℤ)) ∧
    ∃! P : ℚ[X], HsamEventually (fun n => hsamHilbert 𝒜 ℳ n) P ∧ (P ≠ 0 → P.natDegree < r) ∧
      (P ≠ 0 → (∃ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 ∧
          (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ)) ∧
        ∀ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 →
          (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ) →
          1 ≤ c ∧ P.natDegree = c - 1 ∧
            P.leadingCoeff = g.eval 1 / ((c - 1).factorial : ℚ)) := by
  have hfin : Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S :=
    ⟨⟨(Set.finite_range x).toFinset, by rw [Set.Finite.coe_toFinset, hgen]⟩⟩
  have hS : IsNoetherianRing S :=
    Algebra.FiniteType.isNoetherianRing (SetLike.GradeZero.subring 𝒜) S
  have hlen : ∀ n, Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) ≠ ⊤ := by
    intro n
    have := hsam_piece_noetherian 𝒜 ℳ n
    exact Module.length_ne_top
  obtain ⟨N, hN⟩ := hsam_family r (fun n => hsamPiece 𝒜 ℳ n) (fun i => hsamMul 𝒜 ℳ (hx i))
    (fun i j n m => Subtype.ext (smul_comm (x i) (x j) (m : M))) hlen
    (hsam_family_noetherian 𝒜 ℳ x hx hgen)
  have hev := hsam_series_eventually hN
  refine ⟨hlen, ⟨N, hN⟩, hilbertPoly (N.map (Int.castRingHom ℚ)) r, ⟨hev, fun h => ?_, fun h => ?_⟩,
    fun Q hQ => hsam_eventually_unique hQ.1 hev⟩
  · cases r with
    | zero => exact absurd rfl h
    | succ r => exact Nat.lt_succ_of_le (hsam_hilbertPoly_natDegree _ r)
  · have h3 : ∀ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 →
        (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ) →
        1 ≤ c ∧ (hilbertPoly (N.map (Int.castRingHom ℚ)) r).natDegree = c - 1 ∧
          (hilbertPoly (N.map (Int.castRingHom ℚ)) r).leadingCoeff =
            g.eval 1 / ((c - 1).factorial : ℚ) := by
      intro c g hg h1
      have h2 := hsam_eventually_unique hev (hsam_series_eventually h1)
      rw [h2] at h ⊢
      cases c with
      | zero => exact absurd rfl h
      | succ c =>
        have h4 := hsam_hilbertPoly_coeff (g.map (Int.castRingHom ℚ)) c
        have h5 : (g.map (Int.castRingHom ℚ)).eval 1 = (g.eval 1 : ℤ) := by
          rw [← map_one (Int.castRingHom ℚ), eval_map_apply]
          rfl
        rw [h5] at h4
        have h6 : (hilbertPoly (g.map (Int.castRingHom ℚ)) (c + 1)).natDegree = c := by
          refine natDegree_eq_of_le_of_coeff_ne_zero (hsam_hilbertPoly_natDegree _ c) ?_
          rw [h4]
          have : ((g.eval 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg
          positivity
        refine ⟨Nat.succ_le_succ (Nat.zero_le _), h6, ?_⟩
        rw [leadingCoeff, h6, h4]
        rfl
    refine ⟨?_, h3⟩
    exact hsam_cancel r N hN h

end Graded

 

section AssociatedGraded

 

@[book "def:hsam-associated-graded"]
abbrev hsamGraded {A : Type u} [CommRing A] (I : Ideal A) : Type u :=
  acmpGraded I

 

@[book "def:hsam-associated-graded"]
abbrev hsamGradedMod {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  (I.stableFiltration (⊤ : Submodule A M)).submodule ⧸
    (I.map (algebraMap A (reesAlgebra I)) •
      (⊤ : Submodule (reesAlgebra I) (I.stableFiltration (⊤ : Submodule A M)).submodule))

variable {A : Type u} [CommRing A]

 
noncomputable def hsamClass (I : Ideal A) (a : I) : hsamGraded I :=
  Ideal.Quotient.mk _ ⟨monomial 1 (a : A), reesAlgebra.monomial_mem.mpr (by
    rw [pow_one]; exact a.2)⟩

theorem hsam_rees_finite [IsNoetherianRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] [Module.Finite A M] :
    Module.Finite (reesAlgebra I) (I.stableFiltration (⊤ : Submodule A M)).submodule := by
  rw [Module.Finite.iff_fg, Ideal.Filtration.submodule_fg_iff_stable _
    (fun i => IsNoetherian.noetherian _)]
  exact Ideal.stableFiltration_stable I ⊤

 

@[book "lem:hsam-associated-graded"]
theorem hsam_associated_graded [IsNoetherianRing A] {r : ℕ} (I : Ideal A) (a : Fin r → I)
    (hI : I = Ideal.span (Set.range fun i => (a i : A))) (M : Type v) [AddCommGroup M]
    [Module A M] [Module.Finite A M] :
    Algebra.adjoin A (Set.range fun i => hsamClass I (a i)) = ⊤ ∧ IsNoetherianRing (hsamGraded I) ∧
      Module.Finite (hsamGraded I) (hsamGradedMod I M) := by
  have hf := hsam_rees_finite I M
  refine ⟨?_, inferInstance, Module.Finite.of_restrictScalars_finite (reesAlgebra I) _ _⟩
  let y : Fin r → reesAlgebra I := fun i =>
    ⟨monomial 1 (a i : A), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (a i).2)⟩
  have h1 : reesAlgebra I ≤ (Algebra.adjoin A (Set.range y)).map (reesAlgebra I).val := by
    conv_lhs => rw [← adjoin_monomial_eq_reesAlgebra]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ Ideal.span (Set.range fun i => (a i : A)) := by rwa [← hI]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb'
    rw [map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [← smul_eq_mul, map_smul]
    refine Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.mem_map.mpr ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
  have h2 : Algebra.adjoin A (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    rintro p -
    obtain ⟨q, hq, h⟩ := h1 p.2
    rwa [← Subtype.ext h]
  have h3 := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ A
    (I.map (algebraMap A (reesAlgebra I))))) h2
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h3
  exact h3.trans ((AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective A _))

end AssociatedGraded

 

section Samuel

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

theorem hsam_smul_mem {q : Ideal A} {a : A} (ha : a ∈ q) {n : ℕ} {m : M}
    (hm : m ∈ (q ^ n • ⊤ : Submodule A M)) : a • m ∈ (q ^ (n + 1) • ⊤ : Submodule A M) := by
  rw [pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul ha hm

theorem hsam_pow_le (q : Ideal A) (n : ℕ) :
    (q ^ (n + 1) • ⊤ : Submodule A M) ≤ q ^ n • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))

variable (M) in
 
def hsamQuot (q : Ideal A) (n : ℕ) : Submodule A (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) :=
  (q ^ n • ⊤ : Submodule A M).map (q ^ (n + 1) • ⊤ : Submodule A M).mkQ

theorem hsam_mkQ_mem_quot {q : Ideal A} {n : ℕ} {m : M} :
    (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m ∈ hsamQuot M q n ↔
      m ∈ (q ^ n • ⊤ : Submodule A M) := by
  constructor
  · rintro ⟨m', hm', h⟩
    have h1 := (Submodule.Quotient.eq _).mp h
    have h2 := Submodule.sub_mem _ hm' (hsam_pow_le q n h1)
    rwa [sub_sub_cancel] at h2
  · exact fun h => ⟨m, h, rfl⟩

variable (M) in
 
def hsamQuotMul {q : Ideal A} {a : A} (ha : a ∈ q) (n : ℕ) :
    hsamQuot M q n →ₗ[A] hsamQuot M q (n + 1) :=
  (Submodule.mapQ _ _ (LinearMap.lsmul A M a) (fun _ hm => hsam_smul_mem ha hm)).restrict (by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨a • m, hsam_smul_mem ha hm, rfl⟩)

theorem hsam_quotMul_coe {q : Ideal A} {a : A} (ha : a ∈ q) (n : ℕ) {m : M}
    (y : hsamQuot M q n) (h : (y : M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) =
      (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m) :
    (hsamQuotMul M ha n y : M ⧸ (q ^ (n + 1 + 1) • ⊤ : Submodule A M)) =
      (q ^ (n + 1 + 1) • ⊤ : Submodule A M).mkQ (a • m) := by
  rw [hsamQuotMul, LinearMap.coe_restrict_apply, h]
  rfl

theorem hsam_quot_smul {r : ℕ} {q : Ideal A} (x : Fin r → A) (hx : ∀ i, x i ∈ q)
    (N : HsamFamily fun i => hsamQuotMul M (hx i)) (n : ℕ) {a : A}
    (ha : a ∈ Ideal.span (Set.range x)) {m : M}
    (hm : (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m ∈ (N.1 n).map (hsamQuot M q n).subtype) :
    (q ^ (n + 1 + 1) • ⊤ : Submodule A M).mkQ (a • m) ∈
      (N.1 (n + 1)).map (hsamQuot M q (n + 1)).subtype := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp hm
    have h1 : hsamQuotMul M (hx i) n y ∈ N.1 (n + 1) := N.2 i n (Submodule.mem_map_of_mem hy)
    exact Submodule.mem_map.mpr ⟨_, h1, hsam_quotMul_coe (hx i) n y h⟩
  | zero =>
    rw [zero_smul, map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [add_smul, map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_assoc, map_smul]
    exact Submodule.smul_mem _ c ha

theorem hsam_quot_family [IsNoetherianRing A] [Module.Finite A M] {r : ℕ} {q : Ideal A}
    (x : Fin r → A) (hx : ∀ i, x i ∈ q) (hq : q = Ideal.span (Set.range x)) :
    WellFoundedGT (HsamFamily fun i => hsamQuotMul M (hx i)) := by
  let F : HsamFamily (fun i => hsamQuotMul M (hx i)) → q.Filtration M := fun N =>
    { N := fun n => ((N.1 n).map (hsamQuot M q n).subtype).comap
        (q ^ (n + 1) • ⊤ : Submodule A M).mkQ
      mono := fun n m hm => by
        obtain ⟨y, -, h⟩ := hm
        have h1 : m ∈ (q ^ (n + 1) • ⊤ : Submodule A M) := by
          rw [← hsam_mkQ_mem_quot, ← h]
          exact y.2
        have h2 : (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr h1
        rw [Submodule.mem_comap, h2]
        exact zero_mem _
      smul_le := fun n => by
        refine Submodule.smul_le.mpr fun a ha m hm => ?_
        rw [hq] at ha
        exact hsam_quot_smul x hx N n ha hm }
  have hmem : ∀ N n (m : M) (hm : m ∈ (q ^ n • ⊤ : Submodule A M)), m ∈ (F N).N n ↔
      (⟨_, hsam_mkQ_mem_quot.mpr hm⟩ : hsamQuot M q n) ∈ N.1 n := by
    intro N n m hm
    constructor
    · rintro ⟨y, hy, h⟩
      rwa [← show y = (⟨_, hsam_mkQ_mem_quot.mpr hm⟩ : hsamQuot M q n) from Subtype.ext h]
    · exact fun h => ⟨_, h, rfl⟩
  let P := (q.stableFiltration (⊤ : Submodule A M)).submodule
  have hfin : Module.Finite (reesAlgebra q) P := hsam_rees_finite q M
  have hP : IsNoetherian (reesAlgebra q) P := inferInstance
  let g : HsamFamily (fun i => hsamQuotMul M (hx i)) → Submodule (reesAlgebra q) P := fun N =>
    (F N).submodule.comap P.subtype
  have hg : Monotone g := fun N N' h p hp i =>
    Submodule.comap_mono (Submodule.map_mono (h i)) (hp i)
  have hsing : ∀ n (m : M) (hm : m ∈ (q ^ n • ⊤ : Submodule A M)),
      ∃ p : P, ∀ N, p ∈ g N ↔ m ∈ (F N).N n := by
    intro n m hm
    have hs : ∀ G : q.Filtration M, PolynomialModule.single A n m ∈ G.submodule ↔ m ∈ G.N n := by
      intro G
      constructor
      · intro h
        have := h n
        rwa [PolynomialModule.coeff_single, Finsupp.single_eq_same] at this
      · intro h i
        rw [PolynomialModule.coeff_single, Finsupp.single_apply]
        split_ifs with hi
        · exact hi ▸ h
        · exact zero_mem _
    exact ⟨⟨PolynomialModule.single A n m, (hs _).mpr hm⟩, fun N => hs (F N)⟩
  have hi : Function.Injective g := fun N N' h => by
    refine Subtype.ext (funext fun n => ?_)
    ext ⟨y, hy⟩
    obtain ⟨m, hm, rfl⟩ := id hy
    obtain ⟨p, hp⟩ := hsing n m hm
    rw [← hmem N n m hm, ← hmem N' n m hm, ← hp, ← hp, h]
  exact (hg.strictMono_of_injective hi).wellFoundedGT

 

@[book "def:hsam-ideal-of-definition"]
def HsamIdealOfDefinition [IsLocalRing A] (q : Ideal A) : Prop :=
  q ≤ IsLocalRing.maximalIdeal A ∧ ∃ N ≥ 1, IsLocalRing.maximalIdeal A ^ N ≤ q

theorem hsam_maximal_def [IsLocalRing A] : HsamIdealOfDefinition (IsLocalRing.maximalIdeal A) :=
  ⟨le_rfl, 1, le_rfl, by rw [pow_one]⟩

theorem HsamIdealOfDefinition.pow [IsLocalRing A] {q : Ideal A} (hq : HsamIdealOfDefinition q)
    (n : ℕ) : HsamIdealOfDefinition (q ^ (n + 1)) := by
  obtain ⟨h1, N, hN, h2⟩ := hq
  refine ⟨(Ideal.pow_le_self (Nat.succ_ne_zero n)).trans h1, N * (n + 1),
    Nat.mul_pos hN (Nat.succ_pos n), ?_⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono h2 _

theorem hsam_length_ne_top_aux [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M]
    {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    Module.length A (M ⧸ (q • ⊤ : Submodule A M)) ≠ ⊤ := by
  obtain ⟨h1, N, hN, h2⟩ := hq
  have hm : IsLocalRing.maximalIdeal A ∈ q.minimalPrimes :=
    ⟨⟨inferInstance, h1⟩, fun p hp _ => hp.1.le_of_pow_le (h2.trans hp.2)⟩
  have hart := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing q hm
  have hfin : Module.Finite (A ⧸ q) (M ⧸ (q • ⊤ : Submodule A M)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  rw [Module.length_eq_of_surjective (R := A ⧸ q) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

theorem hsam_length_ne_top [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M]
    {q : Ideal A} (hq : HsamIdealOfDefinition q) (n : ℕ) :
    Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) ≠ ⊤ := by
  cases n with
  | zero =>
    have : Subsingleton (M ⧸ (q ^ 0 • ⊤ : Submodule A M)) := by
      rw [Submodule.Quotient.subsingleton_iff, pow_zero, Submodule.one_smul]
    rw [Module.length_eq_zero]
    exact ENat.zero_ne_top
  | succ n => exact hsam_length_ne_top_aux (hq.pow n)

 

@[book "def:hsam-samuel-function"]
noncomputable def hsamLength (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] (n : ℕ) :
    ℕ :=
  (Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M))).toNat

theorem hsam_length_zero (q : Ideal A) : hsamLength q M 0 = 0 := by
  have : Subsingleton (M ⧸ (q ^ 0 • ⊤ : Submodule A M)) := by
    rw [Submodule.Quotient.subsingleton_iff, pow_zero, Submodule.one_smul]
  rw [hsamLength, Module.length_eq_zero]
  rfl

theorem hsam_length_succ (q : Ideal A) (n : ℕ) :
    Module.length A (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) =
      Module.length A (hsamQuot M q n) + Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) := by
  refine Module.length_eq_add_of_exact (hsamQuot M q n).subtype
    (Submodule.mapQ _ _ LinearMap.id (hsam_pow_le q n)) (Submodule.subtype_injective _) ?_ ?_
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨(q ^ (n + 1) • ⊤ : Submodule A M).mkQ m, rfl⟩
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.coe_subtype, Subtype.range_coe]
    exact (Submodule.Quotient.mk_eq_zero _).trans hsam_mkQ_mem_quot.symm

 

@[book "thm:hsam-samuel"]
theorem hsam_samuel [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M] {q : Ideal A}
    (hq : HsamIdealOfDefinition q) {r : ℕ} (x : Fin r → A) (hx : q = Ideal.span (Set.range x)) :
    (∀ n, Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) ≠ ⊤) ∧
      ∃ χ : ℚ[X], (HsamEventually (fun n => hsamLength q M n) χ ∧ χ.degree ≤ r) ∧
        ∀ χ' : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ' → χ' = χ := by
  have hfin := hsam_length_ne_top (M := M) hq
  have hxq : ∀ i, x i ∈ q := fun i => hx ▸ Ideal.subset_span ⟨i, rfl⟩
  have hG : ∀ n, Module.length A (hsamQuot M q n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (hfin (n + 1))
      (Module.length_le_of_injective _ (Submodule.subtype_injective _))
  obtain ⟨N, hN⟩ := hsam_family r (fun n => hsamQuot M q n) (fun i => hsamQuotMul M (hxq i))
    (fun i j n y => by
      obtain ⟨_, m, hm, rfl⟩ := y
      exact Subtype.ext (congrArg (q ^ (n + 1 + 1 + 1) • ⊤ : Submodule A M).mkQ
        (smul_comm (x i) (x j) m))) hG (hsam_quot_family x hxq hx)
  have key : (1 - PowerSeries.X) ^ (r + 1) * PowerSeries.mk (fun n => (hsamLength q M n : ℤ)) =
      ((X * N : ℤ[X]) : PowerSeries ℤ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_X, ← hN, pow_succ, mul_assoc,
      mul_left_comm PowerSeries.X]
    congr 1
    ext n
    rw [sub_mul, one_mul, map_sub]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
        hsam_length_zero]
      rfl
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, hsamLength, hsamLength, hsam_length_succ,
        ENat.toNat_add (hG n) (hfin n)]
      push_cast
      ring
  have hev := hsam_series_eventually key
  exact ⟨hfin, _, ⟨hev, degree_le_of_natDegree_le (hsam_hilbertPoly_natDegree _ r)⟩,
    fun χ' h => hsam_eventually_unique h hev⟩

open Classical in
 

@[book "def:hsam-samuel-function"]
noncomputable def hsamPoly (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] : ℚ[X] :=
  if h : ∃ χ : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ then h.choose else 0

end Samuel

 

section Growth

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
variable {L : Type w} [AddCommGroup L] [Module A L] [Module.Finite A L]

theorem hsam_poly_spec {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    HsamEventually (fun n => hsamLength q M n) (hsamPoly q M) := by
  have h : ∃ χ : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ := by
    obtain ⟨r, x, hx⟩ :=
      Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian q)
    obtain ⟨-, χ, hχ, -⟩ := hsam_samuel (M := M) hq x hx.symm
    exact ⟨χ, hχ.1⟩
  unfold hsamPoly
  split_ifs
  exact h.choose_spec

theorem hsam_poly_large {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (hsamLength q M n : ℚ) = (hsamPoly q M).eval (n : ℚ) :=
  hsam_poly_spec hq

theorem hsam_poly_eq {q : Ideal A} (hq : HsamIdealOfDefinition q) {χ : ℚ[X]}
    (h : HsamEventually (fun n => hsamLength q M n) χ) : hsamPoly q M = χ :=
  hsam_eventually_unique (hsam_poly_spec hq) h

omit [IsNoetherianRing A] [Module.Finite A L] in
theorem hsam_length_le_of_surjective {q : Ideal A} [IsNoetherianRing A]
    (hq : HsamIdealOfDefinition q) (f : M →ₗ[A] L) (hf : Function.Surjective f) (n : ℕ) :
    hsamLength q L n ≤ hsamLength q M n := by
  refine ENat.toNat_le_toNat (Module.length_le_of_surjective
    (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (q ^ n) f)) ?_)
    (hsam_length_ne_top hq n)
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨m, rfl⟩ := hf y
  exact ⟨Submodule.mkQ _ m, rfl⟩

theorem hsam_length_congr {q : Ideal A} (hq : HsamIdealOfDefinition q) (e : M ≃ₗ[A] L) (n : ℕ) :
    hsamLength q L n = hsamLength q M n :=
  le_antisymm (hsam_length_le_of_surjective hq e.toLinearMap e.surjective n)
    (hsam_length_le_of_surjective hq e.symm.toLinearMap e.symm.surjective n)

theorem hsam_poly_congr {q : Ideal A} (hq : HsamIdealOfDefinition q) (e : M ≃ₗ[A] L) :
    hsamPoly q M = hsamPoly q L := by
  refine hsam_poly_eq hq ?_
  obtain ⟨n₀, h⟩ := hsam_poly_large (M := L) hq
  refine ⟨n₀, fun n hn => ?_⟩
  change (hsamLength q M n : ℚ) = _
  rw [← hsam_length_congr hq e n]
  exact h n hn

theorem hsam_length_le_of_le {p q : Ideal A} (hp : HsamIdealOfDefinition p) {n k : ℕ}
    (h : p ^ k ≤ q ^ n) : hsamLength q M n ≤ hsamLength p M k := by
  refine ENat.toNat_le_toNat (Module.length_le_of_surjective
    (Submodule.mapQ _ _ LinearMap.id (Submodule.smul_mono_left h)) ?_) (hsam_length_ne_top hp k)
  intro y
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨Submodule.mkQ _ m, rfl⟩

theorem hsam_poly_nonneg {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ (hsamPoly q M).eval (n : ℚ) := by
  obtain ⟨n₀, h⟩ := hsam_poly_large (M := M) hq
  exact ⟨n₀, fun n hn => by rw [← h n hn]; positivity⟩

theorem hsam_poly_mono {p q : Ideal A} (hp : HsamIdealOfDefinition p)
    (hq : HsamIdealOfDefinition q) (h : ∀ n, hsamLength p M n ≤ hsamLength q L n) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ (hsamPoly p M).eval (n : ℚ) ∧
      (hsamPoly p M).eval (n : ℚ) ≤ (hsamPoly q L).eval (n : ℚ) := by
  obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hp
  obtain ⟨b, hb⟩ := hsam_poly_large (M := L) hq
  refine ⟨max a b, fun n hn => ?_⟩
  rw [← ha n (le_of_max_le_left hn), ← hb n (le_of_max_le_right hn)]
  exact ⟨by positivity, by exact_mod_cast h n⟩

theorem hsam_degree_eq_maximal {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (hsamPoly q M).degree = (hsamPoly (IsLocalRing.maximalIdeal A) M).degree := by
  have hm := hsam_maximal_def (A := A)
  apply le_antisymm
  · obtain ⟨N, hN, hle⟩ := hq.2
    let Q := (hsamPoly (IsLocalRing.maximalIdeal A) M).comp (C (N : ℚ) * X)
    have hQ : Q.degree ≤ (hsamPoly (IsLocalRing.maximalIdeal A) M).degree := by
      rcases eq_or_ne (hsamPoly (IsLocalRing.maximalIdeal A) M) 0 with h | h
      · have h0 : Q = 0 := by simp only [Q, h, zero_comp]
        rw [h0, h]
      · rw [degree_eq_natDegree h]
        refine degree_le_of_natDegree_le (natDegree_comp_le.trans ?_)
        exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
          (mul_one _).le
    refine le_trans (hsam_degree_le ?_) hQ
    obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hq
    obtain ⟨b, hb⟩ := hsam_poly_large (M := M) hm
    refine ⟨max a b, fun n hn => ?_⟩
    have hn2 : b ≤ N * n := (le_of_max_le_right hn).trans (Nat.le_mul_of_pos_left n hN)
    have h1 := hb (N * n) hn2
    have h2 : Q.eval (n : ℚ) = hsamLength (IsLocalRing.maximalIdeal A) M (N * n) := by
      rw [h1]
      simp [Q]
    rw [← ha n (le_of_max_le_left hn), h2]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hsam_length_le_of_le (M := M) (q := q) (n := n) (k := N * n) hm
      (by rw [pow_mul]; exact Ideal.pow_right_mono hle n)
  · exact hsam_degree_le (hsam_poly_mono hm hq fun n =>
      hsam_length_le_of_le hq (Ideal.pow_right_mono hq.1 n))

theorem hsam_length_pos [Nontrivial M] {q : Ideal A} (hq : HsamIdealOfDefinition q) (n : ℕ) :
    0 < hsamLength q M (n + 1) := by
  have h1 : Nontrivial (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro h
    have h2 := Submodule.eq_bot_of_le_smul_of_le_jacobson (q ^ (n + 1)) (⊤ : Submodule A M)
      Module.Finite.fg_top h.ge ((hq.pow n).1.trans (by
        rw [← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson _))
    exact top_ne_bot h2
  exact ENat.toNat_pos (Module.length_pos (R := A)).ne' (hsam_length_ne_top hq (n + 1))

theorem hsam_poly_ne_zero [Nontrivial M] {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamPoly q M ≠ 0 := by
  intro h
  obtain ⟨n₀, hn⟩ := hsam_poly_large (M := M) hq
  have h1 := hn (n₀ + 1) (Nat.le_succ _)
  rw [h, eval_zero] at h1
  have h2 := hsam_length_pos (M := M) hq n₀
  have h3 : hsamLength q M (n₀ + 1) = 0 := by exact_mod_cast h1
  omega

 

@[book "prop:hsam-independent"]
theorem hsam_independent :
    (∀ q q' : Ideal A, HsamIdealOfDefinition q → HsamIdealOfDefinition q' →
      (hsamPoly q M).degree = (hsamPoly q' M).degree) ∧
    (Nontrivial M → ∀ q : Ideal A, HsamIdealOfDefinition q → 0 ≤ (hsamPoly q M).degree) :=
  ⟨fun _ _ hq hq' => (hsam_degree_eq_maximal hq).trans (hsam_degree_eq_maximal hq').symm,
    fun _ _ hq => zero_le_degree_iff.mpr (hsam_poly_ne_zero hq)⟩

variable (A M) in
 

noncomputable def hsamGrowth : WithBot ℕ :=
  (hsamPoly (IsLocalRing.maximalIdeal A) M).degree

variable (A) in
 
noncomputable def hsamDelta : ℕ :=
  sInf {r | ∃ x : Fin r → A, HsamIdealOfDefinition (Ideal.span (Set.range x))}

variable (A) in
theorem hsam_delta_spec :
    ∃ x : Fin (hsamDelta A) → A, HsamIdealOfDefinition (Ideal.span (Set.range x)) := by
  refine Nat.sInf_mem (s := {r | ∃ x : Fin r → A,
    HsamIdealOfDefinition (Ideal.span (Set.range x))}) ?_
  obtain ⟨r, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A))
  exact ⟨r, x, by rw [Ideal.span, hx]; exact hsam_maximal_def⟩

 

@[book "prop:hsam-d-le-delta"]
theorem hsam_d_le_delta : hsamGrowth A A ≤ (hsamDelta A : WithBot ℕ) := by
  obtain ⟨x, hx⟩ := hsam_delta_spec A
  obtain ⟨-, χ, hχ, -⟩ := hsam_samuel (M := A) hx x rfl
  rw [hsamGrowth, ← hsam_degree_eq_maximal hx, hsam_poly_eq hx hχ.1]
  exact hχ.2

theorem hsam_growth_le_of_surjective (f : M →ₗ[A] L) (hf : Function.Surjective f) :
    hsamGrowth A L ≤ hsamGrowth A M :=
  hsam_degree_le (hsam_poly_mono hsam_maximal_def hsam_maximal_def
    (hsam_length_le_of_surjective hsam_maximal_def f hf))

 

omit [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M] in
theorem hsam_length_sub (P : Submodule A M) (q : Ideal A) (n : ℕ) :
    Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) =
      Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype) +
        Module.length A ((M ⧸ P) ⧸ (q ^ n • ⊤ : Submodule A (M ⧸ P))) := by
  refine Module.length_eq_add_of_exact
    (Submodule.mapQ _ _ P.subtype le_rfl)
    (Submodule.mapQ _ _ P.mkQ (Submodule.smul_top_le_comap_smul_top (q ^ n) P.mkQ)) ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : (q ^ n • ⊤ : Submodule A M).mkQ m.1 = 0 := hy
    have h2 : m.1 ∈ (q ^ n • ⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp h1
    exact (Submodule.Quotient.mk_eq_zero _).mpr h2
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ m, rfl⟩
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have h1 : P.mkQ m ∈ (q ^ n • ⊤ : Submodule A (M ⧸ P)) :=
        (Submodule.Quotient.mk_eq_zero _).mp h
      have h2 : (q ^ n • ⊤ : Submodule A (M ⧸ P)) = (q ^ n • ⊤ : Submodule A M).map P.mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [h2] at h1
      obtain ⟨m', hm', h3⟩ := h1
      have h4 : m - m' ∈ P := (Submodule.Quotient.eq P).mp h3.symm
      refine ⟨Submodule.mkQ _ ⟨m - m', h4⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      rw [Submodule.coe_subtype, sub_sub_cancel_left]
      exact Submodule.neg_mem _ hm'
    · rintro ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [show P.mkQ (P.subtype p) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr p.2]
      exact zero_mem _

theorem hsam_additive_sub (P : Submodule A M) [Nontrivial P] {q : Ideal A}
    (hq : HsamIdealOfDefinition q) :
    ∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q (M ⧸ P) + hsamPoly q P - ρ ∧
      ρ.degree < hsamGrowth A P := by
  refine ⟨hsamPoly q (M ⧸ P) + hsamPoly q P - hsamPoly q M, by ring, ?_⟩
  obtain ⟨-, c, hc⟩ := acmp_artin_rees q P
  have hP0 : hsamPoly q P ≠ 0 := hsam_poly_ne_zero hq
  rw [hsamGrowth, ← hsam_degree_eq_maximal hq]
  refine lt_of_le_of_lt (hsam_degree_le ?_) (hsam_shift hP0 (c : ℚ))
  obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hq
  obtain ⟨b, hb⟩ := hsam_poly_large (M := P) hq
  obtain ⟨d, hd⟩ := hsam_poly_large (M := M ⧸ P) hq
  refine ⟨a + (b + c) + d, fun n hn => ?_⟩
  have h1 := ha n (by omega)
  have h2 := hb n (by omega)
  have h3 := hd n (by omega)
  have h4 := hb (n - c) (by omega)
  have hcn : c ≤ n := by omega
  rw [Nat.cast_sub hcn] at h4
  have h5 : (q ^ n • ⊤ : Submodule A P) ≤ (q ^ n • ⊤ : Submodule A M).comap P.subtype :=
    Submodule.smul_top_le_comap_smul_top (q ^ n) P.subtype
  have h6 : (q ^ n • ⊤ : Submodule A M).comap P.subtype ≤ (q ^ (n - c) • ⊤ : Submodule A P) := by
    intro p hp
    have h7 := (hc n hcn).2.2 ⟨p.2, hp⟩
    have h8 : (q ^ (n - c) • ⊤ : Submodule A P).map P.subtype = q ^ (n - c) • P := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
    rw [← h8] at h7
    obtain ⟨p', hp', h9⟩ := h7
    rwa [← Subtype.ext h9]
  have hsurj : ∀ (U V : Submodule A P) (h : U ≤ V),
      Function.Surjective (Submodule.mapQ U V LinearMap.id h) := by
    intro U V h y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ m, rfl⟩
  have hfin := hsam_length_ne_top (M := M) hq n
  have hfin' := hsam_length_ne_top (M := P) hq n
  have hle : Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype) ≤
      Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A P)) :=
    Module.length_le_of_surjective _ (hsurj _ _ h5)
  have hsum := hsam_length_sub P q n
  have h10 : hsamLength q M n =
      (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat +
        hsamLength q (M ⧸ P) n := by
    rw [hsamLength, hsum, ENat.toNat_add (ne_top_of_le_ne_top hfin' hle)
      (hsam_length_ne_top hq n)]
    rfl
  have h11 := ENat.toNat_le_toNat hle hfin'
  have h12 := ENat.toNat_le_toNat (Module.length_le_of_surjective _ (hsurj _ _ h6))
    (ne_top_of_le_ne_top hfin' hle)
  have h11' : (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat ≤
    hsamLength q P n := h11
  have h12' : hsamLength q P (n - c) ≤
    (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat := h12
  simp only [eval_sub, eval_add, eval_comp, eval_X, eval_C]
  rw [← h1, ← h2, ← h3, ← h4]
  have h10' := congrArg (Nat.cast (R := ℚ)) h10
  push_cast at h10'
  have h11'' := (Nat.cast_le (α := ℚ)).mpr h11'
  have h12'' := (Nat.cast_le (α := ℚ)).mpr h12'
  constructor <;> linarith

 

@[book "lem:hsam-additive"]
theorem hsam_additive {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N] [Nontrivial N]
    (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q L + hsamPoly q N - ρ ∧ ρ.degree < hsamGrowth A N) ∧
      hsamGrowth A M = max (hsamGrowth A N) (hsamGrowth A L) := by
  have key : ∀ {q : Ideal A}, HsamIdealOfDefinition q →
      ∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q L + hsamPoly q N - ρ ∧
        ρ.degree < hsamGrowth A N := by
    intro q hq
    let e : N ≃ₗ[A] LinearMap.range f := LinearEquiv.ofInjective f hf
    have : Nontrivial (LinearMap.range f) := e.symm.toEquiv.nontrivial
    let e' : (M ⧸ LinearMap.range f) ≃ₗ[A] L :=
      (Submodule.quotEquivOfEq _ _ hfg.linearMap_ker_eq.symm).trans
        (g.quotKerEquivOfSurjective hg)
    obtain ⟨ρ, h1, h2⟩ := hsam_additive_sub (LinearMap.range f) hq
    refine ⟨ρ, ?_, ?_⟩
    · rw [h1, hsam_poly_congr hq e', hsam_poly_congr hq e]
    · rwa [hsamGrowth, hsam_poly_congr hsam_maximal_def e]
  refine ⟨key hq, ?_⟩
  obtain ⟨ρ, h1, h2⟩ := key (hsam_maximal_def (A := A))
  have hN0 : hsamPoly (IsLocalRing.maximalIdeal A) N ≠ 0 := hsam_poly_ne_zero hsam_maximal_def
  have h3 : (hsamPoly (IsLocalRing.maximalIdeal A) N - ρ).degree =
      (hsamPoly (IsLocalRing.maximalIdeal A) N).degree := degree_sub_eq_left_of_degree_lt h2
  have h4 : (hsamPoly (IsLocalRing.maximalIdeal A) N - ρ).leadingCoeff =
      (hsamPoly (IsLocalRing.maximalIdeal A) N).leadingCoeff :=
    leadingCoeff_sub_of_degree_lt h2
  have h5 := hsam_leadingCoeff_nonneg (hsam_poly_nonneg (M := N) (hsam_maximal_def (A := A)))
  have h6 := hsam_leadingCoeff_nonneg (hsam_poly_nonneg (M := L) (hsam_maximal_def (A := A)))
  have h7 : (hsamPoly (IsLocalRing.maximalIdeal A) N).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr hN0
  rw [hsamGrowth, h1, add_sub_assoc, degree_add_eq_of_leadingCoeff_add_ne_zero, h3, max_comm]
  · rfl
  · rw [h4]
    have := lt_of_le_of_ne h5 h7.symm
    linarith

theorem hsam_add_one_le {a b : WithBot ℕ} (h : a < b) : a + 1 ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add]; exact bot_le
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd h not_lt_bot
    | coe b => exact WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h))

 

@[book "cor:hsam-drop"]
theorem hsam_drop [Nontrivial M] (x : A) (hx : ∀ u : M, x • u = 0 → u = 0) :
    hsamGrowth A (M ⧸ (Ideal.span {x} • ⊤ : Submodule A M)) + 1 ≤ hsamGrowth A M := by
  have hinj : Function.Injective (LinearMap.lsmul A M x) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    exact fun u hu => hx u hu
  have hex : Function.Exact (LinearMap.lsmul A M x)
      (Ideal.span {x} • ⊤ : Submodule A M).mkQ := by
    intro m
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  obtain ⟨⟨ρ, h1, h2⟩, -⟩ := hsam_additive (LinearMap.lsmul A M x)
    (Ideal.span {x} • ⊤ : Submodule A M).mkQ hinj (Submodule.mkQ_surjective _) hex
    (hsam_maximal_def (A := A))
  have h3 : hsamPoly (IsLocalRing.maximalIdeal A)
      (M ⧸ (Ideal.span {x} • ⊤ : Submodule A M)) = ρ := by
    linear_combination -h1
  rw [← h3] at h2
  exact hsam_add_one_le h2

end Growth

 

section Dimension

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem hsam_chain (k : ℕ) : ∀ (I : Ideal A) (l : LTSeries (PrimeSpectrum A)), l.length = k →
    I ≤ l.head.asIdeal → (k : WithBot ℕ) ≤ hsamGrowth A (A ⧸ I) := by
  induction k with
  | zero =>
    intro I l _ hI
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
      l.head.isPrime.ne_top (top_le_iff.mp (h ▸ hI))
    exact (hsam_independent (A := A) (M := A ⧸ I)).2 this _ hsam_maximal_def
  | succ k ih =>
    intro I l hl hI
    have h0 : l.length ≠ 0 := by omega
    let p : Ideal A := l.head.asIdeal
    have hlt : l.head < (l.tail h0).head := by
      rw [RelSeries.head_tail]
      exact l.strictMono (by
        rw [Fin.lt_def]
        have : l.length + 1 ≠ 1 := by omega
        simp [Nat.mod_eq_of_lt (by omega : 1 < l.length + 1)])
    obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt (show p < (l.tail h0).head.asIdeal from hlt)
    have hp : p.IsPrime := l.head.isPrime
    have h1 := ih (p ⊔ Ideal.span {x}) (l.tail h0) (by rw [RelSeries.tail_length]; omega)
      (sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx1))
    have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    have h2 := hsam_drop (A := A) (M := A ⧸ p) x (by
      intro u hu
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
      have h3 : Ideal.Quotient.mk p (x * u) = 0 := hu
      rw [Ideal.Quotient.eq_zero_iff_mem] at h3 ⊢
      exact (hp.mem_or_mem h3).resolve_left hx0)
    let f : (A ⧸ p) →ₗ[A] A ⧸ (p ⊔ Ideal.span {x}) :=
      Submodule.mapQ p (p ⊔ Ideal.span {x}) LinearMap.id le_sup_left
    have hf : (Ideal.span {x} • ⊤ : Submodule A (A ⧸ p)) ≤ LinearMap.ker f := by
      refine Submodule.smul_le.mpr fun a ha y _ => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      exact Ideal.mul_mem_right y _ (Ideal.mem_sup_right ha)
    have h4 := hsam_growth_le_of_surjective (Submodule.liftQ _ f hf) (by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨Submodule.mkQ _ (Submodule.mkQ _ y), rfl⟩)
    have h5 := hsam_growth_le_of_surjective
      (Submodule.mapQ I p LinearMap.id hI : (A ⧸ I) →ₗ[A] A ⧸ p) (by
        intro y
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
        exact ⟨Submodule.mkQ _ y, rfl⟩)
    refine le_trans ?_ (h2.trans h5)
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (h1.trans h4) 1

 
noncomputable def hsamGrowth' (A : Type u) [CommRing A] [IsLocalRing A] (M : Type v)
    [AddCommGroup M] [Module A M] : WithBot ℕ∞ :=
  (hsamGrowth A M).map (Nat.cast : ℕ → ℕ∞)

theorem hsam_growth_le_iff {a b : WithBot ℕ} :
    a.map (Nat.cast : ℕ → ℕ∞) ≤ b.map (Nat.cast : ℕ → ℕ∞) ↔ a ≤ b :=
  WithBot.map_le_iff _ Nat.cast_le

theorem hsam_quotient_dim_le (I : Ideal A) : prspDim (A ⧸ I) ≤ hsamGrowth' A (A ⧸ I) := by
  refine iSup_le fun l => ?_
  let f : PrimeSpectrum (A ⧸ I) → PrimeSpectrum A :=
    PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf : StrictMono f := by
    refine Monotone.strictMono_of_injective (fun p p' h => Ideal.comap_mono h) ?_
    exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  have h := hsam_chain l.length I (l.map f hf) rfl (by
    intro a ha
    change Ideal.Quotient.mk I a ∈ l.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _)
  exact hsam_growth_le_iff.mpr h

theorem hsam_growth_bot_quotient : hsamGrowth A (A ⧸ (⊥ : Ideal A)) = hsamGrowth A A := by
  rw [hsamGrowth, hsamGrowth, hsam_poly_congr hsam_maximal_def
    ((⊥ : Submodule A A).quotEquivOfEqBot rfl)]

 

@[book "prop:hsam-dim-le-d"]
theorem hsam_dim_le_d : prspDim A ≤ hsamGrowth' A A ∧ ∃ d : ℕ, prspDim A = d := by
  have h : prspDim A ≤ hsamGrowth' A A := by
    have h1 := hsam_quotient_dim_le (⊥ : Ideal A)
    rw [hsamGrowth', hsam_growth_bot_quotient] at h1
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)).symm.le.trans h1
  refine ⟨h, ?_⟩
  have h2 : hsamGrowth A A ≤ _ := hsam_d_le_delta
  have h3 := h.trans (hsam_growth_le_iff.mpr h2)
  have h4 : prspDim A ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h4
  rw [← ha] at h3 ⊢
  have h5 : a ≤ (hsamDelta A : ℕ∞) := WithBot.coe_le_coe.mp h3
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h5)
  exact ⟨d, rfl⟩

omit [IsNoetherianRing A] in
theorem hsam_delta_le {d : ℕ} (x : Fin d → A)
    (hx : HsamIdealOfDefinition (Ideal.span (Set.range x))) : hsamDelta A ≤ d :=
  Nat.sInf_le ⟨x, hx⟩

theorem hsam_def_of_radical {q : Ideal A} (h : q.radical = IsLocalRing.maximalIdeal A) :
    HsamIdealOfDefinition q := by
  obtain ⟨n, hn⟩ := q.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  rw [h] at hn
  exact ⟨h ▸ Ideal.le_radical, n + 1, Nat.succ_pos n,
    (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩

 

@[book "thm:hsam-dimension"]
theorem hsam_dimension : prspDim A = hsamGrowth' A A ∧ hsamGrowth' A A = (hsamDelta A : ℕ) := by
  obtain ⟨h1, d, hd⟩ := hsam_dim_le_d (A := A)
  have h2 : hsamGrowth' A A ≤ (hsamDelta A : ℕ) := hsam_growth_le_iff.mpr hsam_d_le_delta
  obtain ⟨x, -, hx⟩ := (kpit_converse (A := A)).2 d hd
  have h3 : hsamDelta A ≤ d := hsam_delta_le x (hsam_def_of_radical hx)
  have h4 : ((hsamDelta A : ℕ) : WithBot ℕ∞) ≤ prspDim A := by
    rw [hd]
    exact_mod_cast h3
  exact ⟨le_antisymm h1 (h2.trans h4), le_antisymm h2 (h4.trans h1)⟩

end Dimension

section Change

variable {A : Type u} [CommRing A]

theorem hsam_length_ring_change {B : Type w} [CommRing B] [Algebra A B]
    (h : Function.Surjective (algebraMap A B)) {N : Type v} [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] (q : Ideal A) (n : ℕ) :
    hsamLength (q.map (algebraMap A B)) N n = hsamLength q N n := by
  have h1 : ((q.map (algebraMap A B)) ^ n • ⊤ : Submodule B N).restrictScalars A =
      (q ^ n • ⊤ : Submodule A N) := by
    rw [← Ideal.map_pow, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  unfold hsamLength
  rw [← Module.length_eq_of_surjective (S := A) h]
  exact congrArg ENat.toNat ((Submodule.quotEquivOfEq _ _ h1.symm).trans
    (Submodule.Quotient.restrictScalarsEquiv A _)).length_eq.symm

theorem hsam_poly_of_length {B : Type w} [CommRing B] {M : Type v} [AddCommGroup M] [Module A M]
    {M' : Type*} [AddCommGroup M'] [Module B M'] {q : Ideal A} {q' : Ideal B}
    (h : ∀ n, hsamLength q M n = hsamLength q' M' n) : hsamPoly q M = hsamPoly q' M' := by
  have h1 : hsamLength q M = hsamLength q' M' := funext h
  unfold hsamPoly
  rw [h1]

end Change

section Module

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

theorem hsam_quotient_growth {I : Ideal A} (hI : I ≠ ⊤) :
    hsamGrowth' A (A ⧸ I) = prspDim (A ⧸ I) := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm : (IsLocalRing.maximalIdeal A).map (algebraMap A (A ⧸ I)) =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [(hsam_dimension (A := A ⧸ I)).1, hsamGrowth', hsamGrowth', hsamGrowth, hsamGrowth, ← hm,
    hsam_poly_of_length (hsam_length_ring_change (A := A) (B := A ⧸ I) (N := A ⧸ I)
      Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal A))]

theorem hsam_poly_of_subsingleton [Subsingleton M] {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamPoly q M = 0 := by
  refine hsam_poly_eq hq ⟨0, fun n _ => ?_⟩
  have h : hsamLength q M n = 0 :=
    congrArg ENat.toNat (Module.length_eq_zero (R := A) (M := M ⧸ (q ^ n • ⊤ : Submodule A M)))
  change (hsamLength q M n : ℚ) = _
  rw [h, eval_zero, Nat.cast_zero]

theorem hsam_growth_of_subsingleton [Subsingleton M] : hsamGrowth A M = ⊥ := by
  rw [hsamGrowth, hsam_poly_of_subsingleton hsam_maximal_def, degree_zero]

theorem hsam_growth_pi (s : ℕ) : hsamGrowth A (Fin s → M) ≤ hsamGrowth A M := by
  rcases subsingleton_or_nontrivial M with h | h
  · rw [hsam_growth_of_subsingleton]
    exact bot_le
  induction s with
  | zero =>
    rw [hsam_growth_of_subsingleton]
    exact bot_le
  | succ s ih =>
    have h1 := (hsam_additive (M := Fin (s + 1) → M) (L := Fin s → M)
      (LinearMap.single A (fun _ : Fin (s + 1) => M) 0) (LinearMap.funLeft A M Fin.succ)
      (fun a b h => by simpa using congrFun h 0) (fun y => ⟨Fin.cons 0 y, rfl⟩) (by
        intro y
        constructor
        · intro hy
          refine ⟨y 0, funext (Fin.cases ?_ fun i => ?_)⟩
          · simp
          · have h2 : y i.succ = 0 := congrFun hy i
            simp [h2]
        · rintro ⟨m, rfl⟩
          funext i
          simp [LinearMap.funLeft_apply])
      (hsam_maximal_def (A := A))).2
    rw [h1]
    exact max_le le_rfl ih

theorem hsam_growth_le_of_injective {N : Type w} [AddCommGroup N] [Module A N] [Module.Finite A N]
    [Nontrivial N] (f : N →ₗ[A] M) (hf : Function.Injective f) :
    hsamGrowth A N ≤ hsamGrowth A M := by
  rw [(hsam_additive f (LinearMap.range f).mkQ hf (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range f) (hsam_maximal_def (A := A))).2]
  exact le_max_left _ _

 

@[book "cor:hsam-module-dimension"]
theorem hsam_module_dimension [Nontrivial M] :
    hsamGrowth' A M = prspDim (A ⧸ Module.annihilator A M) := by
  have hI : Module.annihilator A M ≠ ⊤ := by
    intro h
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have h1 : (1 : A) ∈ Module.annihilator A M := h ▸ Submodule.mem_top
    exact hm (by rw [← one_smul A m]; exact Module.mem_annihilator.mp h1 m)
  have : Nontrivial (A ⧸ Module.annihilator A M) := Ideal.Quotient.nontrivial_iff.mpr hI
  rw [← hsam_quotient_growth hI]
  obtain ⟨s, x, hx⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.fg_top (R := A) (M := M))
  have hgen : ∀ m : M, ∃ c : Fin s → A, ∑ i, c i • x i = m := fun m =>
    (Submodule.mem_span_range_iff_exists_fun A).mp (hx ▸ Submodule.mem_top)
  refine congrArg (WithBot.map _) (le_antisymm ?_ ?_)
  · let f : (Fin s → A ⧸ Module.annihilator A M) →ₗ[A] M :=
      ∑ i, (Submodule.liftQ (Module.annihilator A M) (LinearMap.toSpanSingleton A M (x i))
        (fun a ha => Module.mem_annihilator.mp ha (x i))) ∘ₗ LinearMap.proj i
    refine (hsam_growth_le_of_surjective f fun m => ?_).trans (hsam_growth_pi s)
    obtain ⟨c, hc⟩ := hgen m
    refine ⟨fun i => Submodule.mkQ _ (c i), ?_⟩
    rw [LinearMap.sum_apply]
    exact hc
  · let g : (A ⧸ Module.annihilator A M) →ₗ[A] (Fin s → M) :=
      Submodule.liftQ (Module.annihilator A M)
        (LinearMap.pi fun i => LinearMap.toSpanSingleton A M (x i))
        (fun a ha => funext fun i => Module.mem_annihilator.mp ha (x i))
    refine (hsam_growth_le_of_injective g ?_).trans (hsam_growth_pi s)
    refine LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ fun a ha => ?_)
    refine Module.mem_annihilator.mpr fun m => ?_
    obtain ⟨c, rfl⟩ := hgen m
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : a • x i = 0 := congrFun ha i
    rw [smul_comm, h1, smul_zero]

end Module

section Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

 

@[book "cor:hsam-completion"]
theorem hsam_completion :
    ∃ _ : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A),
      prspDim (AdicCompletion (IsLocalRing.maximalIdeal A) A) = prspDim A ∧
        ∀ n, hsamLength (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
          (AdicCompletion (IsLocalRing.maximalIdeal A) A) n =
            hsamLength (IsLocalRing.maximalIdeal A) A n := by
  obtain ⟨hl, -, h⟩ := acmp_local (IsLocalRing.maximalIdeal A)
  have hfg : (IsLocalRing.maximalIdeal A).FG := IsNoetherian.noetherian _
  have hm := (h hfg).1
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  have hlen : ∀ n, hsamLength
      (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
      (AdicCompletion (IsLocalRing.maximalIdeal A) A) n =
        hsamLength (IsLocalRing.maximalIdeal A) A n := by
    intro n
    obtain ⟨hker, hiso, -⟩ := acmp_complete (IsLocalRing.maximalIdeal A) hfg A
    obtain ⟨e⟩ := hiso n
    rw [hm]
    generalize IsLocalRing.maximalIdeal A = m at *
    let J : Ideal (AdicCompletion m A) := (m.map (algebraMap A (AdicCompletion m A))) ^ n
    have hJ : (J • ⊤ : Submodule (AdicCompletion m A) (AdicCompletion m A)) = J := by
      rw [smul_eq_mul, Ideal.mul_top]
    have hJ' : J.restrictScalars A = (m ^ n • ⊤ : Submodule A (AdicCompletion m A)) := by
      rw [Ideal.smul_top_eq_map, Ideal.map_pow]
    have hsurj : Function.Surjective (algebraMap A (AdicCompletion m A ⧸ J)) := by
      intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval m A n y)
      refine ⟨a, ?_⟩
      refine (Ideal.Quotient.eq (I := J)).mpr ?_
      have h1 : algebraMap A (AdicCompletion m A) a - y ∈
          LinearMap.ker (AdicCompletion.eval m A n) := by
        rw [LinearMap.mem_ker, map_sub, ← ha]
        exact sub_self _
      rw [hker n, ← hJ'] at h1
      exact h1
    unfold hsamLength
    refine congrArg ENat.toNat ?_
    change Module.length (AdicCompletion m A) (AdicCompletion m A ⧸
      (J • ⊤ : Submodule (AdicCompletion m A) (AdicCompletion m A))) = _
    rw [(Submodule.quotEquivOfEq _ _ hJ).length_eq,
      Module.length_eq_of_surjective (S := AdicCompletion m A) (R := AdicCompletion m A ⧸ J)
        Ideal.Quotient.mk_surjective, ← Module.length_eq_of_surjective (S := A) hsurj,
      ← e.length_eq]
    exact (((Submodule.quotEquivOfEq _ _ hJ'.symm).trans
      (Submodule.Quotient.restrictScalarsEquiv A J)).length_eq).symm
  refine ⟨hl, ?_, hlen⟩
  rw [(hsam_dimension (A := AdicCompletion (IsLocalRing.maximalIdeal A) A)).1,
    (hsam_dimension (A := A)).1, hsamGrowth', hsamGrowth', hsamGrowth, hsamGrowth,
    hsam_poly_of_length hlen]

end Completion

section Parameters

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

 

@[book "prop:hsam-hypersurface"]
theorem hsam_hypersurface (f : A) (hf : f ∈ IsLocalRing.maximalIdeal A) :
    (prspDim A ≤ prspDim (A ⧸ Ideal.span {f}) + 1 ∧
        prspDim (A ⧸ Ideal.span {f}) ≤ prspDim A) ∧
      (prspDim (A ⧸ Ideal.span {f}) + 1 = prspDim A ↔
        ∀ p : PrimeSpectrum A, prspDim (A ⧸ p.asIdeal) = prspDim A → f ∉ p.asIdeal) ∧
      (f ∈ nonZeroDivisors A → prspDim (A ⧸ Ideal.span {f}) + 1 = prspDim A) := by
  have h1 : prspDim A ≤ prspDim (A ⧸ Ideal.span {f}) + 1 := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_encard ({f} : Set A)
      (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, ← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson _ hf))
    rw [Set.encard_singleton] at h
    exact h
  have h2 : prspDim (A ⧸ Ideal.span {f}) ≤ prspDim A := ringKrullDim_quotient_le _
  have hI : Ideal.span {f} ≠ ⊤ := fun h =>
    Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal A) inferInstance
      (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf))
  have : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ Ideal.span {f}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine ⟨⟨h1, h2⟩, ?_, fun h => le_antisymm (ringKrullDim_quotient_succ_le_of_nonZeroDivisor h) h1⟩
  obtain ⟨d, hd⟩ := (hsam_dim_le_d (A := A)).2
  obtain ⟨e, he⟩ := (hsam_dim_le_d (A := A ⧸ Ideal.span {f})).2
  constructor
  · intro h p hp hfp
    have h3 : prspDim (A ⧸ p.asIdeal) ≤ prspDim (A ⧸ Ideal.span {f}) :=
      ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr hfp))
        (Ideal.Quotient.factor_surjective _)
    rw [hp, ← h, he] at h3
    have h4 : e + 1 ≤ e := by exact_mod_cast h3
    omega
  · intro h
    by_contra hne
    rw [hd, he] at h1 h2 hne
    have h3 : d ≤ e + 1 := by exact_mod_cast h1
    have h4 : e ≤ d := by exact_mod_cast h2
    have h5 : e + 1 ≠ d := fun h => hne (by exact_mod_cast h)
    obtain rfl : e = d := by omega
    obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp he.ge
    let φ : PrimeSpectrum (A ⧸ Ideal.span {f}) → PrimeSpectrum A :=
      PrimeSpectrum.comap (Ideal.Quotient.mk _)
    have hφ : StrictMono φ := by
      refine Monotone.strictMono_of_injective (fun p p' h => Ideal.comap_mono h) ?_
      exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    refine h (φ l.head) (le_antisymm (ringKrullDim_quotient_le _) ?_) ?_
    · rw [hd, prspDim, ringKrullDim_quotient, ← hl]
      refine Order.le_krullDim_iff.mpr ⟨⟨l.length, fun i => ⟨φ (l i), ?_⟩, fun i => ?_⟩, rfl⟩
      · exact hφ.monotone (l.monotone (Fin.zero_le i))
      · exact hφ (l.step i)
    · change Ideal.Quotient.mk _ f ∈ l.head.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      exact zero_mem _

omit [IsNoetherianRing A] in
 

@[book "def:hsam-parameters"]
structure HsamParameters {d : ℕ} (x : Fin d → A) : Prop where
  dim : prspDim A = d
  ideal : HsamIdealOfDefinition (Ideal.span (Set.range x))

theorem hsam_parameters_one {d : ℕ} (hd : prspDim A = d) : ∃ x : Fin d → A, HsamParameters x := by
  have h : d = hsamDelta A := by
    have h1 := hsam_dimension (A := A)
    rw [← h1.1, hd] at h1
    exact_mod_cast h1.2
  subst h
  obtain ⟨x, hx⟩ := hsam_delta_spec A
  exact ⟨x, hd, hx⟩

omit [IsNoetherianRing A] in
theorem hsam_def_map {I J : Ideal A} [IsLocalRing (A ⧸ I)] (hIJ : I ≤ J)
    (hI : I ≤ IsLocalRing.maximalIdeal A) :
    HsamIdealOfDefinition (J.map (Ideal.Quotient.mk I)) ↔ HsamIdealOfDefinition J := by
  have hm : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk I) =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hc : ∀ K : Ideal A, I ≤ K →
      (K.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) ≤ K := by
    intro K hK
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_le le_rfl hK
  unfold HsamIdealOfDefinition
  rw [← hm]
  constructor
  · rintro ⟨h1, N, hN, h2⟩
    refine ⟨Ideal.le_comap_map.trans ((Ideal.comap_mono h1).trans (hc _ hI)), N, hN, ?_⟩
    rw [← Ideal.map_pow] at h2
    exact Ideal.le_comap_map.trans ((Ideal.comap_mono h2).trans (hc _ hIJ))
  · rintro ⟨h1, N, hN, h2⟩
    refine ⟨Ideal.map_mono h1, N, hN, ?_⟩
    rw [← Ideal.map_pow]
    exact Ideal.map_mono h2

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem hsam_span_append {i e : ℕ} (x : Fin i → A) (y : Fin e → A) :
    Ideal.span (Set.range (Fin.append x y)) =
      Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
    · rw [Fin.append_right]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
  · refine sup_le ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨k, rfl⟩
    · exact Ideal.subset_span ⟨Fin.castAdd e k, Fin.append_left x y k⟩
    · exact Ideal.subset_span ⟨Fin.natAdd i k, Fin.append_right x y k⟩

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem hsam_map_append {i e : ℕ} (x : Fin i → A) (y : Fin e → A) :
    (Ideal.span (Set.range (Fin.append x y))).map (Ideal.Quotient.mk (Ideal.span (Set.range x))) =
      Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span (Set.range x)) (y j)) := by
  rw [hsam_span_append, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
    ← Set.range_comp]
  rfl

 

@[book "prop:hsam-parameters-exist"]
theorem hsam_parameters_exist {d : ℕ} (hd : prspDim A = d) :
    (∃ x : Fin d → A, HsamParameters x) ∧
      (∀ (i : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) →
        prspDim A ≤ prspDim (A ⧸ Ideal.span (Set.range x)) + i) ∧
      ∀ (i e : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) → d = i + e →
        ((∃ y : Fin e → A, HsamParameters (Fin.append x y)) ↔
          prspDim (A ⧸ Ideal.span (Set.range x)) = e) := by
  have two : ∀ (i : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) →
      prspDim A ≤ prspDim (A ⧸ Ideal.span (Set.range x)) + i := by
    classical
    intro i x hx
    have hs : ((Finset.univ.image x : Finset A) : Set A) = Set.range x := by simp
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) (by
      rw [hs]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, ← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson _ (hx j))
    rw [hs] at h
    refine h.trans (add_le_add_right ?_ _)
    have hc : (Finset.univ.image x).card ≤ i := Finset.card_image_le.trans (by simp)
    exact_mod_cast hc
  refine ⟨hsam_parameters_one hd, two, fun i e x hx hde => ?_⟩
  have hI : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hx j
  have : Nontrivial (A ⧸ Ideal.span (Set.range x)) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal A) inferInstance (top_le_iff.mp (h ▸ hI))
  have : IsLocalRing (A ⧸ Ideal.span (Set.range x)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hle : ∀ y : Fin e → A, Ideal.span (Set.range x) ≤ Ideal.span (Set.range (Fin.append x y)) :=
    fun y => by rw [hsam_span_append]; exact le_sup_left
  constructor
  · rintro ⟨y, -, hy⟩
    have h1 := (hsam_def_map (hle y) hI).mpr hy
    rw [hsam_map_append] at h1
    have h2 := hsam_delta_le _ h1
    have h3 := hsam_dimension (A := A ⧸ Ideal.span (Set.range x))
    have h4 := two i x hx
    rw [hd, h3.1, h3.2] at h4
    have h5 : d ≤ hsamDelta (A ⧸ Ideal.span (Set.range x)) + i := by exact_mod_cast h4
    rw [h3.1, h3.2, show hsamDelta (A ⧸ Ideal.span (Set.range x)) = e by omega]
  · intro h
    obtain ⟨y', -, hy'⟩ := hsam_parameters_one h
    choose y hy using fun j => Ideal.Quotient.mk_surjective (y' j)
    obtain rfl : (fun j => Ideal.Quotient.mk (Ideal.span (Set.range x)) (y j)) = y' := funext hy
    refine ⟨y, by rw [hd, hde], (hsam_def_map (hle y) hI).mp ?_⟩
    rw [hsam_map_append]
    exact hy'

end Parameters

section Multiplicity

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
variable {L : Type w} [AddCommGroup L] [Module A L] [Module.Finite A L]

omit [IsNoetherianRing A] [Module.Finite A M] in
 

@[book "def:hsam-multiplicity"]
noncomputable def hsamMultiplicity (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] : ℚ :=
  (hsamDelta A).factorial * (hsamPoly q M).coeff (hsamDelta A)

theorem hsam_degree_le_delta {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (hsamPoly q M).degree ≤ hsamDelta A := by
  rw [hsam_degree_eq_maximal hq]
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (hsam_growth_le_of_surjective f hf).trans ((hsam_growth_pi n).trans hsam_d_le_delta)

theorem hsam_coeff_int {P : ℚ[X]} {d : ℕ} (hd : P.degree ≤ d) {h : ℕ → ℕ}
    (hP : ∃ n₀ : ℕ, ∀ n ≥ n₀, (h n : ℚ) = P.eval (n : ℚ)) :
    ∃ z : ℤ, (d.factorial : ℚ) * P.coeff d = z := by
  by_cases h0 : P.coeff d = 0
  · exact ⟨0, by rw [h0, mul_zero, Int.cast_zero]⟩
  obtain rfl : P.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le hd) h0
  obtain ⟨n₀, hn⟩ := hP
  have h1 := congrFun P.fwdDiff_iter_degree_eq_factorial (n₀ : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : (P.leadingCoeff • (P.natDegree.factorial : ℚ → ℚ)) (n₀ : ℚ) =
      (P.natDegree.factorial : ℚ) * P.coeff P.natDegree := by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [← h2, ← h1]
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1),
    ((-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k) * (h (n₀ + k) : ℤ), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 := hn (n₀ + k) (Nat.le_add_right _ _)
  rw [Nat.cast_add] at h3
  rw [nsmul_one, ← h3, zsmul_eq_mul]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem hsam_multiplicity_nat {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ e : ℕ, hsamMultiplicity q M = e := by
  obtain ⟨z, hz⟩ := hsam_coeff_int (hsam_degree_le_delta (M := M) hq) (hsam_poly_large hq)
  have h1 : 0 ≤ hsamMultiplicity q M :=
    mul_nonneg (Nat.cast_nonneg _)
      (hsam_coeff_nonneg (hsam_degree_le_delta hq) (hsam_poly_nonneg hq))
  have h2 : hsamMultiplicity q M = z := hz
  rw [h2] at h1 ⊢
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.mp h1)
  exact ⟨e, Int.cast_natCast e⟩

theorem hsam_multiplicity_pos_iff {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    0 < hsamMultiplicity q M ↔ hsamGrowth A M = hsamDelta A := by
  obtain ⟨e, he⟩ := hsam_multiplicity_nat (M := M) hq
  have h1 : 0 < hsamMultiplicity q M ↔ hsamMultiplicity q M ≠ 0 := by
    rw [he]
    exact_mod_cast Nat.pos_iff_ne_zero
  rw [h1, hsamGrowth, ← hsam_degree_eq_maximal hq, hsamMultiplicity]
  have h2 : ((hsamDelta A).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  constructor
  · intro h
    exact le_antisymm (hsam_degree_le_delta hq) (le_degree_of_ne_zero (right_ne_zero_of_mul h))
  · exact fun h => mul_ne_zero h2 (coeff_ne_zero_of_eq_degree h)

 

@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_one {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (∃ e : ℕ, hsamMultiplicity q M = e) ∧
      (0 < hsamMultiplicity q M ↔ hsamGrowth A M = hsamDelta A) ∧ 1 ≤ hsamMultiplicity q A := by
  refine ⟨hsam_multiplicity_nat hq, hsam_multiplicity_pos_iff hq, ?_⟩
  have h1 : hsamGrowth A A = hsamDelta A := by
    refine le_antisymm hsam_d_le_delta ?_
    exact hsam_growth_le_iff.mp (hsam_dimension (A := A)).2.ge
  have h2 := (hsam_multiplicity_pos_iff (M := A) hq).mpr h1
  obtain ⟨e, he⟩ := hsam_multiplicity_nat (M := A) hq
  rw [he] at h2 ⊢
  exact_mod_cast h2

 

@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_two {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamMultiplicity q M = hsamMultiplicity q N + hsamMultiplicity q L := by
  unfold hsamMultiplicity
  rw [← mul_add]
  congr 1
  rcases subsingleton_or_nontrivial N with h | h
  · have hg' : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      obtain ⟨n, rfl⟩ := (hfg m).mp hm
      rw [Subsingleton.elim n 0, map_zero]
    rw [hsam_poly_of_subsingleton (M := N) hq,
      hsam_poly_congr hq (LinearEquiv.ofBijective g ⟨hg', hg⟩), coeff_zero, zero_add]
  · obtain ⟨⟨ρ, h1, h2⟩, -⟩ := hsam_additive f g hf hg hfg hq
    have h3 : ρ.coeff (hsamDelta A) = 0 := by
      refine coeff_eq_zero_of_degree_lt (h2.trans_le ?_)
      exact hsam_degree_le_delta hsam_maximal_def
    rw [h1, coeff_sub, coeff_add, h3, sub_zero, add_comm]

 

@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_three {q q' : Ideal A} (hq : HsamIdealOfDefinition q)
    (hq' : HsamIdealOfDefinition q') (h : q ≤ q') :
    hsamMultiplicity q' M ≤ hsamMultiplicity q M := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← sub_nonneg, ← coeff_sub]
  refine hsam_coeff_nonneg ((degree_sub_le _ _).trans
    (max_le (hsam_degree_le_delta hq) (hsam_degree_le_delta hq'))) ?_
  obtain ⟨n₀, hn⟩ := hsam_poly_mono (M := M) (L := M) hq' hq fun n =>
    hsam_length_le_of_le hq (Ideal.pow_right_mono h n)
  exact ⟨n₀, fun n h1 => by rw [eval_sub, sub_nonneg]; exact (hn n h1).2⟩

theorem hsam_of_poly {χ : ℚ[X]} {d : ℕ} (hd : χ.degree = d)
    (h : HsamEventually (fun n => hsamLength (IsLocalRing.maximalIdeal A) A n) χ) :
    prspDim A = d ∧
      hsamMultiplicity (IsLocalRing.maximalIdeal A) A = d.factorial * χ.coeff d := by
  have h1 := hsam_poly_eq hsam_maximal_def h
  have h2 : hsamGrowth' A A = (d : ℕ) := by
    rw [hsamGrowth', hsamGrowth, h1, hd]
    rfl
  have h3 := (hsam_dimension (A := A)).2
  rw [h2] at h3
  have h4 : d = hsamDelta A := by exact_mod_cast h3
  refine ⟨(hsam_dimension (A := A)).1.trans h2, ?_⟩
  rw [hsamMultiplicity, h1, h4]

end Multiplicity

 

section Hypersurface

open MvPolynomial in
instance hsam_vars_maximal (k : Type u) [Field k] (r : ℕ) :
    (idealOfVars (Fin r) k).IsMaximal := by
  have h : idealOfVars (Fin r) k = RingHom.ker (constantCoeff : MvPolynomial (Fin r) k →+* k) := by
    ext p
    rw [← pow_one (idealOfVars (Fin r) k), mem_pow_idealOfVars_iff', RingHom.mem_ker]
    constructor
    · intro h
      exact h 0 (by rw [map_zero]; exact Nat.one_pos)
    · intro h x hx
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
      rw [hx]
      exact h
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨MvPolynomial.C a, constantCoeff_C _ a⟩

 

abbrev HsamAffine (k : Type u) [Field k] (r : ℕ) : Type u :=
  Localization.AtPrime (MvPolynomial.idealOfVars (Fin r) k)

instance hsam_affine_noetherian (k : Type u) [Field k] (r : ℕ) :
    IsNoetherianRing (HsamAffine k r) :=
  IsLocalization.isNoetherianRing (MvPolynomial.idealOfVars (Fin r) k).primeCompl _ inferInstance

 
noncomputable def hsamExponents (r n : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.range n).biUnion fun j => Finset.finsuppAntidiag Finset.univ j

theorem hsam_mem_exponents {r n : ℕ} {d : Fin r →₀ ℕ} : d ∈ hsamExponents r n ↔ d.degree < n := by
  rw [hsamExponents, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [Finset.mem_finsuppAntidiag] at h
    rw [Finsupp.degree_eq_sum, h.1]
    exact Finset.mem_range.mp hj
  · intro h
    refine ⟨d.degree, Finset.mem_range.mpr h, ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum d).symm, Finset.subset_univ _⟩

theorem hsam_card_exponents {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (hsamExponents r n).card = (n + r - 1).choose r := by
  rw [hsamExponents, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    | succ n =>
      rw [Nat.sum_range_multichoose, show n + 1 + r - 1 = n + r by omega]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_finsuppAntidiag] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

variable {k : Type u} [Field k] {r : ℕ}

open MvPolynomial in
theorem hsam_poly_length (n : ℕ) :
    Module.length k (MvPolynomial (Fin r) k ⧸ idealOfVars (Fin r) k ^ n) =
      (hsamExponents r n).card := by
  classical
  let φ : MvPolynomial (Fin r) k →ₗ[k] (hsamExponents r n → k) :=
    LinearMap.pi fun d => lcoeff k d.1
  have hφ : Function.Surjective φ := by
    intro g
    refine ⟨∑ d, monomial d.1 (g d), funext fun e => ?_⟩
    change (∑ d, monomial d.1 (g d) : MvPolynomial (Fin r) k).coeff e.1 = g e
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro d _ hd
      rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => hd (Subtype.ext h)]
    · exact fun h => absurd (Finset.mem_univ e) h
  have hker : LinearMap.ker φ = (idealOfVars (Fin r) k ^ n).restrictScalars k := by
    ext p
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff']
    constructor
    · exact fun h x hx => congrFun h ⟨x, hsam_mem_exponents.mpr hx⟩
    · exact fun h => funext fun d => h d.1 (hsam_mem_exponents.mp d.2)
  rw [← (((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivOfSurjective hφ)).symm.trans
      (Submodule.Quotient.restrictScalarsEquiv k _)).length_eq, Module.length_eq_finrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem hsam_enat_eq_one {a b : ℕ∞} (h : 1 = a * b) : b = 1 := by
  have ha : a ≠ 0 := fun h0 => one_ne_zero (h.trans (by rw [h0, zero_mul]))
  have hb : b ≠ 0 := fun h0 => one_ne_zero (h.trans (by rw [h0, mul_zero]))
  exact le_antisymm ((le_mul_of_one_le_left zero_le
    (Order.one_le_iff_ne_zero.mpr ha)).trans h.ge) (Order.one_le_iff_ne_zero.mpr hb)

theorem hsam_affine_length (hr : 1 ≤ r) (n : ℕ) :
    Module.length (HsamAffine k r)
      (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n) =
        ((n + r - 1).choose r : ℕ) := by
  have h1 : ∀ n, Module.length k
      (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n) =
        ((n + r - 1).choose r : ℕ) := by
    intro n
    rw [← hsam_card_exponents hr, ← hsam_poly_length (k := k)]
    exact (((IsLocalization.AtPrime.equivQuotMaximalIdealPow
      (MvPolynomial.idealOfVars (Fin r) k) (HsamAffine k r) n).restrictScalars
        k).toLinearEquiv.length_eq).symm
  have h2 := fun n => IsLocalRing.length_restrictScalars k (HsamAffine k r)
    (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n)
  have h3 := h2 1
  rw [h1, show 1 + r - 1 = r by omega, Nat.choose_self, Nat.cast_one] at h3
  have h4 := h2 n
  rw [h1, hsam_enat_eq_one h3, mul_one] at h4
  exact h4.symm

theorem hsam_length_quot {R : Type u} [CommRing R] (m : Ideal R) (f : R) (s n : ℕ)
    (hf : f ∈ m ^ s) (h : ∀ a, a * f ∈ m ^ n → a ∈ m ^ (n - s)) :
    Module.length R (R ⧸ m ^ n) = Module.length R (R ⧸ m ^ (n - s)) +
      Module.length R ((R ⧸ Ideal.span {f}) ⧸
        (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f}))) := by
  have h1 : m ^ (n - s) ≤ Submodule.comap (LinearMap.lsmul R R f) (m ^ n) := by
    intro a ha
    have h2 := Ideal.mul_mem_mul hf ha
    rw [← pow_add] at h2
    exact Ideal.pow_le_pow_right (by omega) h2
  have h2 : (m ^ n : Submodule R R) ≤ (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})).comap
      (Ideal.span {f} : Submodule R R).mkQ := by
    intro a ha
    have h3 := Submodule.smul_mem_smul ha
      (Submodule.mem_top (x := (Ideal.span {f} : Submodule R R).mkQ 1))
    rwa [← map_smul, smul_eq_mul, mul_one] at h3
  refine Module.length_eq_add_of_exact (Submodule.mapQ _ _ _ h1) (Submodule.mapQ _ _ _ h2) ?_ ?_ ?_
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    have h3 : (m ^ n : Submodule R R).mkQ (f * a) = 0 := hy
    have h4 : f * a ∈ m ^ n := (Submodule.Quotient.mk_eq_zero _).mp h3
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h a (by rwa [mul_comm]))
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ a, rfl⟩
  · intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro hy
      have h3 : (Ideal.span {f} : Submodule R R).mkQ b ∈
          (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})) :=
        (Submodule.Quotient.mk_eq_zero _).mp hy
      have h4 : (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})) =
          (m ^ n • ⊤ : Submodule R R).map (Ideal.span {f} : Submodule R R).mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [h4] at h3
      obtain ⟨b', hb', h5⟩ := h3
      have h6 : b - b' ∈ Ideal.span {f} := (Submodule.Quotient.eq _).mp h5.symm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h6
      refine ⟨Submodule.mkQ _ c, (Submodule.Quotient.eq _).mpr ?_⟩
      have h7 : f * c - b = -b' := by
        rw [mul_comm, hc]
        ring
      have h8 : b' ∈ m ^ n := by
        rwa [SetLike.mem_coe, smul_eq_mul, Ideal.mul_top] at hb'
      change f * c - b ∈ m ^ n
      rw [h7]
      exact neg_mem h8
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have h3 : (Ideal.span {f} : Submodule R R).mkQ (f * c) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr
          (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self f))
      change (Ideal.span {f} : Submodule R R).mkQ (f * c) ∈ _
      rw [h3]
      exact zero_mem _

open MvPolynomial in
theorem hsam_sub_component {c : ℕ} {g : MvPolynomial (Fin r) k}
    (hg : g ∈ idealOfVars (Fin r) k ^ c) :
    g - homogeneousComponent c g ∈ idealOfVars (Fin r) k ^ (c + 1) := by
  classical
  rw [mem_pow_idealOfVars_iff'] at hg ⊢
  intro x hx
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · rw [hg x (by omega), sub_zero]

open MvPolynomial in
theorem hsam_mem_pow_of_mul {s t : ℕ} {f p : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1))
    (h : p * f ∈ idealOfVars (Fin r) k ^ t) : p ∈ idealOfVars (Fin r) k ^ (t - s) := by
  classical
  by_contra hp
  have hex : ∃ b, p ∉ idealOfVars (Fin r) k ^ b := ⟨t - s, hp⟩
  have hb := Nat.find_spec hex
  have hbt : Nat.find hex ≤ t - s := Nat.find_min' hex hp
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hb ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hpa : p ∈ idealOfVars (Fin r) k ^ a := by
    by_contra h1
    have := Nat.find_min' hex h1
    omega
  rw [ha] at hb hbt
  have hP := hsam_sub_component hpa
  have hF := hsam_sub_component hf
  have hP0 : homogeneousComponent a p ≠ 0 := fun h0 => hb (by rwa [h0, sub_zero] at hP)
  have hF0 : homogeneousComponent s f ≠ 0 := fun h0 => hf' (by rwa [h0, sub_zero] at hF)
  have hPa : homogeneousComponent a p ∈ idealOfVars (Fin r) k ^ a := by
    have h1 := sub_mem hpa (Ideal.pow_le_pow_right (Nat.le_succ a) hP)
    rwa [sub_sub_cancel] at h1
  have h1 := Ideal.mul_mem_mul hP hf
  have h2 := Ideal.mul_mem_mul hPa hF
  rw [← pow_add] at h1 h2
  have h3 : homogeneousComponent a p * homogeneousComponent s f ∈
      idealOfVars (Fin r) k ^ (a + s + 1) := by
    have h4 := sub_mem (sub_mem (Ideal.pow_le_pow_right (show a + s + 1 ≤ t by omega) h)
      (Ideal.pow_le_pow_right (show a + s + 1 ≤ a + 1 + s by omega) h1))
        (Ideal.pow_le_pow_right (show a + s + 1 ≤ a + (s + 1) by omega) h2)
    convert h4 using 1
    ring
  refine mul_ne_zero hP0 hF0 (MvPolynomial.ext _ _ fun x => ?_)
  change _ = (0 : k)
  by_cases hx : x.degree = a + s
  · exact (mem_pow_idealOfVars_iff' _ _).mp h3 x (by omega)
  · exact ((homogeneousComponent_isHomogeneous a p).mul
      (homogeneousComponent_isHomogeneous s f)).coeff_eq_zero hx

theorem hsam_algebraMap_mem {n : ℕ} {x : MvPolynomial (Fin r) k} :
    algebraMap _ (HsamAffine k r) x ∈ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n ↔
      x ∈ MvPolynomial.idealOfVars (Fin r) k ^ n := by
  rw [← Ideal.mem_under,
    IsLocalization.AtPrime.under_maximalIdeal_pow (MvPolynomial.idealOfVars (Fin r) k)]

theorem hsam_hypersurface_local {s : ℕ} (hs : 1 ≤ s) {f : MvPolynomial (Fin r) k}
    (hf : f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s) :
    IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) := by
  have h1 : algebraMap _ (HsamAffine k r) f ∈ IsLocalRing.maximalIdeal (HsamAffine k r) := by
    rw [← pow_one (IsLocalRing.maximalIdeal (HsamAffine k r)), hsam_algebraMap_mem]
    exact Ideal.pow_le_pow_right hs hf
  have : Nontrivial (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h => Ideal.IsPrime.ne_top
      (I := IsLocalRing.maximalIdeal (HsamAffine k r)) inferInstance
        (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr h1))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem hsam_affine_hsamLength (hr : 1 ≤ r) (n : ℕ) :
    hsamLength (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) n =
      (n + r - 1).choose r := by
  have h : (IsLocalRing.maximalIdeal (HsamAffine k r) ^ n • ⊤ :
      Submodule (HsamAffine k r) (HsamAffine k r)) =
        IsLocalRing.maximalIdeal (HsamAffine k r) ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  rw [hsamLength, (Submodule.quotEquivOfEq _ _ h).length_eq, hsam_affine_length hr]
  rfl

theorem hsam_hypersurface_length (hr : 1 ≤ r) {s : ℕ} {f : MvPolynomial (Fin r) k}
    (hf : f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s)
    (hf' : f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1))
    [IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})] (n : ℕ) :
    (n + r - 1).choose r = (n - s + r - 1).choose r +
      hsamLength (IsLocalRing.maximalIdeal
        (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
        (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n := by
  have hm : (IsLocalRing.maximalIdeal (HsamAffine k r)).map (algebraMap (HsamAffine k r)
      (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})) =
        IsLocalRing.maximalIdeal
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have h1 := hsam_length_quot (IsLocalRing.maximalIdeal (HsamAffine k r))
    (algebraMap _ (HsamAffine k r) f) s n (hsam_algebraMap_mem.mpr hf) (by
      intro a ha
      obtain ⟨p, t, rfl⟩ := IsLocalization.exists_mk'_eq
        (MvPolynomial.idealOfVars (Fin r) k).primeCompl a
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_iff,
        hsam_algebraMap_mem, mul_comm] at ha
      rw [IsLocalization.mk'_mem_iff, hsam_algebraMap_mem]
      exact hsam_mem_pow_of_mul hf hf' ha)
  rw [hsam_affine_length hr, hsam_affine_length hr] at h1
  rw [← hm, hsam_length_ring_change Ideal.Quotient.mk_surjective, hsamLength]
  have h2 := congrArg ENat.toNat h1
  have h3 : Module.length (HsamAffine k r)
      ((HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) ⧸
        (IsLocalRing.maximalIdeal (HsamAffine k r) ^ n • ⊤ : Submodule (HsamAffine k r)
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))) ≠ ⊤ :=
    hsam_length_ne_top hsam_maximal_def n
  rw [ENat.toNat_add (ENat.natCast_ne_top _) h3] at h2
  exact h2

 

@[book "prop:hsam-hypersurface-lengths"]
theorem hsam_hypersurface_lengths (k : Type u) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    (∀ n, hsamLength (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) n =
      (n + r - 1).choose r) ∧
    ∀ (f : MvPolynomial (Fin r) k) (s : ℕ), 1 ≤ s →
      f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s →
      f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1) →
      ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}), ∀ n,
        (s ≤ n → hsamLength (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n =
            (n + r - 1).choose r - (n - s + r - 1).choose r) ∧
        (n ≤ s → hsamLength (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n =
            (n + r - 1).choose r) := by
  refine ⟨hsam_affine_hsamLength hr, fun f s hs hf hf' => ?_⟩
  have hl := hsam_hypersurface_local hs hf
  refine ⟨hl, fun n => ⟨fun _ => ?_, fun hn => ?_⟩⟩
  · rw [hsam_hypersurface_length hr hf hf' n, Nat.add_sub_cancel_left]
  · have h := hsam_hypersurface_length hr hf hf' n
    rw [Nat.sub_eq_zero_of_le hn, Nat.choose_eq_zero_of_lt (by omega : 0 + r - 1 < r),
      zero_add] at h
    exact h.symm

 
noncomputable def hsamBinomial (r : ℕ) : ℚ[X] :=
  C ((r.factorial : ℚ)⁻¹) * ascPochhammer ℚ r

theorem hsam_binomial_eval (r n : ℕ) :
    (hsamBinomial r).eval (n : ℚ) = ((n + r - 1).choose r : ℕ) := by
  have h0 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [hsamBinomial, eval_mul, eval_C, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, inv_mul_cancel_left₀ h0]

theorem hsam_binomial_natDegree (r : ℕ) : (hsamBinomial r).natDegree = r := by
  have h0 : (r.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
  rw [hsamBinomial, natDegree_C_mul h0, ascPochhammer_natDegree]

theorem hsam_binomial_coeff (r : ℕ) : (hsamBinomial r).coeff r = (r.factorial : ℚ)⁻¹ := by
  have h1 : (ascPochhammer ℚ r).coeff r = 1 := by
    have h2 := (monic_ascPochhammer ℚ r).coeff_natDegree
    rwa [ascPochhammer_natDegree] at h2
  rw [hsamBinomial, coeff_C_mul, h1, mul_one]

theorem hsam_shift_coeff {P : ℚ[X]} {m : ℕ} (hP : P.natDegree = m + 1) (c : ℚ) :
    (P - P.comp (X - C c)).coeff m = c * (m + 1) * P.coeff (m + 1) := by
  have h1 : P.comp (X - C c) = taylor (-c) P := by
    rw [taylor_apply, C_neg, sub_eq_add_neg]
  have h2 : (hasseDeriv m P).natDegree < 2 := by
    have := natDegree_hasseDeriv_le P m
    omega
  rw [coeff_sub, h1, taylor_coeff, eval_eq_sum_range' h2, Finset.sum_range_succ,
    Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self,
    add_comm 1 m, Nat.choose_succ_self_right]
  push_cast
  ring

 

@[book "prop:hsam-plane-curve"]
theorem hsam_plane_curve (k : Type u) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    hsamMultiplicity (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) = 1 ∧
    ∀ (f : MvPolynomial (Fin r) k) (s : ℕ), 1 ≤ s →
      f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s →
      f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1) →
      ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}),
        prspDim (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) + 1 = r ∧
        hsamMultiplicity (IsLocalRing.maximalIdeal
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) = s := by
  have h0 : ∀ r : ℕ, (r.factorial : ℚ) ≠ 0 := fun r => by exact_mod_cast Nat.factorial_ne_zero r
  have hQ : ∀ r, hsamBinomial r ≠ 0 := fun r h => by
    have h1 := hsam_binomial_coeff r
    rw [h, coeff_zero] at h1
    exact inv_ne_zero (h0 r) h1.symm
  constructor
  · have h1 := (hsam_of_poly (A := HsamAffine k r) (χ := hsamBinomial r) (d := r)
      (by rw [degree_eq_natDegree (hQ r), hsam_binomial_natDegree])
      ⟨0, fun n _ => by
        change ((hsamLength _ _ n : ℕ) : ℚ) = _
        rw [hsam_affine_hsamLength hr, hsam_binomial_eval]⟩).2
    rw [h1, hsam_binomial_coeff, mul_inv_cancel₀ (h0 r)]
  · intro f s hs hf hf'
    have hl := hsam_hypersurface_local hs hf
    refine ⟨hl, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    let D : ℚ[X] := hsamBinomial (m + 1) - (hsamBinomial (m + 1)).comp (X - C (s : ℚ))
    have hc : D.coeff m = s * (m + 1) * ((m + 1).factorial : ℚ)⁻¹ := by
      rw [← hsam_binomial_coeff]
      exact hsam_shift_coeff (hsam_binomial_natDegree _) _
    have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hm0 : (m + 1 : ℚ) ≠ 0 := by positivity
    have hc0 : D.coeff m ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (mul_ne_zero hs0 hm0) (inv_ne_zero (h0 _))
    have hD0 : D ≠ 0 := fun h => hc0 (by rw [h, coeff_zero])
    have hD : D.degree = m := by
      refine le_antisymm ?_ (le_degree_of_ne_zero hc0)
      have h1 := hsam_shift (hQ (m + 1)) (s : ℚ)
      rw [degree_eq_natDegree (hQ (m + 1)), hsam_binomial_natDegree] at h1
      have h2 : D.degree < ((m + 1 : ℕ) : WithBot ℕ) := h1
      rw [degree_eq_natDegree hD0] at h2 ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h2)
    obtain ⟨h1, h2⟩ := hsam_of_poly
      (A := HsamAffine k (m + 1) ⧸ Ideal.span {algebraMap _ (HsamAffine k (m + 1)) f}) hD
      ⟨s, fun n hn => by
        change ((hsamLength _ _ n : ℕ) : ℚ) = _
        have h3 := congrArg (Nat.cast (R := ℚ)) (hsam_hypersurface_length hr hf hf' n)
        have h4 : ((n - s : ℕ) : ℚ) = n - s := Nat.cast_sub hn
        rw [eval_sub, eval_comp, eval_sub, eval_X, eval_C, ← h4, hsam_binomial_eval,
          hsam_binomial_eval, h3, Nat.cast_add, add_sub_cancel_left]⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      rfl
    · rw [h2, hc, Nat.factorial_succ]
      push_cast
      have := h0 m
      field_simp

end Hypersurface

 

section GradedHom

variable {S : Type u} [CommRing S] {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ)
variable [GradedRing 𝒜] {B : Type w} [CommRing B]

 

noncomputable def hsamHom (φ : S →+* B) : S →+* B[X] :=
  (DirectSum.toSemiring (fun n => ((monomial n).toAddMonoidHom.comp φ.toAddMonoidHom).comp
    (AddSubmonoidClass.subtype (𝒜 n))) (by
      change monomial 0 (φ (1 : S)) = 1
      rw [map_one]
      rfl) (by
      intro i j a b
      change monomial (i + j) (φ ((a : S) * b)) = monomial i (φ a) * monomial j (φ b)
      rw [map_mul, monomial_mul_monomial])).comp
    (DirectSum.decomposeRingEquiv 𝒜 : S →+* DirectSum ℕ fun i => 𝒜 i)

theorem hsam_hom_homog (φ : S →+* B) {n : ℕ} {s : S} (hs : s ∈ 𝒜 n) :
    hsamHom 𝒜 φ s = monomial n (φ s) := by
  have h1 : DirectSum.decomposeRingEquiv 𝒜 s = DirectSum.of (fun i => 𝒜 i) n ⟨s, hs⟩ :=
    DirectSum.decompose_of_mem 𝒜 hs
  rw [hsamHom, RingHom.comp_apply, RingHom.coe_coe, h1, DirectSum.toSemiring_of]
  rfl

theorem hsam_hom_coeff (φ : S →+* B) (s : S) (n : ℕ) :
    (hsamHom 𝒜 φ s).coeff n = φ (DirectSum.decompose 𝒜 s n) := by
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rw [hsam_hom_homog 𝒜 φ m.2, coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 h, map_zero]
  | add a b ha hb =>
    rw [map_add, coeff_add, ha, hb, ← map_add, DirectSum.decompose_add, DirectSum.add_apply]
    rfl

variable (φ : S →+* B) {I : Ideal B} (h : ∀ n, ∀ s ∈ 𝒜 n, φ s ∈ I ^ n)

 

noncomputable def hsamToGraded : S →+* hsamGraded I :=
  (Ideal.Quotient.mk _).comp ((hsamHom 𝒜 φ).codRestrict (reesAlgebra I) fun s n => by
    rw [hsam_hom_coeff]
    exact h n _ (DirectSum.decompose 𝒜 s n).2)

theorem hsam_toGraded_homog {n : ℕ} {s : S} (hs : s ∈ 𝒜 n) (hs' : φ s ∈ I ^ n) :
    hsamToGraded 𝒜 φ h s =
      Ideal.Quotient.mk _ ⟨monomial n (φ s), reesAlgebra.monomial_mem.mpr hs'⟩ :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (hsam_hom_homog 𝒜 φ hs))

theorem hsam_toGraded_eq_zero {s : S} :
    hsamToGraded 𝒜 φ h s = 0 ↔ ∀ n, φ (DirectSum.decompose 𝒜 s n) ∈ I ^ (n + 1) := by
  refine (Ideal.Quotient.eq_zero_iff_mem.trans (mem_map_algebraMap_reesAlgebra_iff _)).trans
    (forall_congr' fun n => ?_)
  rw [← hsam_hom_coeff]
  rfl

theorem hsam_toGraded_surjective
    (h' : ∀ n, ∀ b ∈ I ^ n, ∃ s ∈ 𝒜 n, b - φ s ∈ I ^ (n + 1)) :
    Function.Surjective (hsamToGraded 𝒜 φ h) := by
  classical
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  choose t ht ht' using fun n => h' n (p.1.coeff n) (p.2 n)
  refine ⟨∑ i ∈ p.1.support, t i, Ideal.Quotient.eq.mpr
    ((mem_map_algebraMap_reesAlgebra_iff _).mpr fun n => ?_)⟩
  change (hsamHom 𝒜 φ (∑ i ∈ p.1.support, t i) - p.1).coeff n ∈ _
  have h1 : (hsamHom 𝒜 φ (∑ i ∈ p.1.support, t i)).coeff n =
      if n ∈ p.1.support then φ (t n) else 0 := by
    rw [map_sum, finsetSum_coeff, ← Finset.sum_ite_eq' p.1.support n fun i => φ (t i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsam_hom_homog 𝒜 φ (ht i), coeff_monomial, Finsupp.single_apply]
  rw [coeff_sub, h1]
  split_ifs with hn
  · rw [← neg_sub]
    exact neg_mem (ht' n)
  · rw [notMem_support_iff.mp hn, sub_zero]
    exact zero_mem _

end GradedHom

section Vertex

theorem hsam_local_approx {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal] (n : ℕ)
    (a : Localization.AtPrime p) :
    ∃ x : R, a - algebraMap R _ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n := by
  obtain ⟨y, hy⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow p
    (Localization.AtPrime p) n).surjective (Ideal.Quotient.mk _ a)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, Ideal.Quotient.eq.mp hy.symm⟩

variable {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) [GradedRing 𝒜]

theorem hsam_irrelevant_maximal (h0 : IsField (SetLike.GradeZero.subring 𝒜)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have h2 : (DirectSum.decompose 𝒜 (1 : S) 0 : S) = 0 := h1
    rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))] at h2
    obtain ⟨a, b, hab⟩ := h0.exists_pair_ne
    exact hab (Subtype.ext (by rw [← mul_one (a : S), ← mul_one (b : S), h2, mul_zero, mul_zero]))
  · intro J x hJ hx hxJ
    have hx0 : (DirectSum.decompose 𝒜 x 0 : S) ≠ 0 := hx
    obtain ⟨b, hb⟩ := h0.mul_inv_cancel
      (a := ⟨(DirectSum.decompose 𝒜 x 0 : S), (DirectSum.decompose 𝒜 x 0).2⟩)
      (fun h => hx0 (congrArg Subtype.val h))
    have hb' : (DirectSum.decompose 𝒜 x 0 : S) * b = 1 := congrArg Subtype.val hb
    have h1 : x - DirectSum.decompose 𝒜 x 0 ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
      change (DirectSum.decompose 𝒜 (x - DirectSum.decompose 𝒜 x 0) 0 : S) = 0
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
        DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x 0).2, sub_self]
    have h2 := J.mul_mem_right (b : S) (J.sub_mem hxJ (hJ h1))
    rwa [sub_sub_cancel, hb'] at h2

variable {𝒜}

theorem hsam_component_mem (hS : HsamGeneratedInDegreeOne 𝒜) (x : S) (n : ℕ) :
    (DirectSum.decompose 𝒜 x n : S) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
  have h1 : hsamHom 𝒜 (RingHom.id S) x ∈
      reesAlgebra (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    have hx : x ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (𝒜 1 : Set S) :=
      hS ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [hsam_hom_homog 𝒜 _ hx, reesAlgebra.monomial_mem, pow_one]
      exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hx
    | algebraMap c =>
      change hsamHom 𝒜 (RingHom.id S) (c : S) ∈ _
      rw [hsam_hom_homog 𝒜 _ c.2, reesAlgebra.monomial_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have h2 := h1 n
  rwa [hsam_hom_coeff] at h2

theorem hsam_component_zero {x : S} {n i : ℕ}
    (hx : x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n) (hi : i < n) :
    (DirectSum.decompose 𝒜 x i : S) = 0 := by
  have h1 : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (Ideal.span {(X : S[X])}).comap (hsamHom 𝒜 (RingHom.id S)) := by
    intro y hy
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff, hsam_hom_coeff]
    exact hy
  have h2 := Ideal.le_comap_pow _ n (Ideal.pow_right_mono h1 n hx)
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
  have h3 := h2 i hi
  rwa [hsam_hom_coeff] at h3

theorem hsam_mem_irrelevant_pow (hS : HsamGeneratedInDegreeOne 𝒜) {x : S} {n : ℕ}
    (hx : ∀ i < n, (DirectSum.decompose 𝒜 x i : S) = 0) :
    x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases hi : i < n
  · rw [hx i hi]
    exact zero_mem _
  · exact Ideal.pow_le_pow_right (not_lt.mp hi) (hsam_component_mem hS x i)

 

@[book "lem:hsam-vertex"]
theorem hsam_vertex (h0 : IsField (SetLike.GradeZero.subring 𝒜))
    (hS : HsamGeneratedInDegreeOne 𝒜) :
    ∃ _ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal,
      (∀ n, Nonempty ((Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal ⧸
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ^ n) ≃ₐ[S]
            (S ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n))) ∧
      ∃ e : S ≃+* hsamGraded (IsLocalRing.maximalIdeal
          (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)),
        ∀ n, ∀ s ∈ 𝒜 n, ∃ hs, e s = Ideal.Quotient.mk _
          ⟨monomial n (algebraMap S _ s), reesAlgebra.monomial_mem.mpr hs⟩ := by
  have hmax := hsam_irrelevant_maximal 𝒜 h0
  let φ := algebraMap S (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
  let m := IsLocalRing.maximalIdeal
    (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
  have hmem : ∀ n x, φ x ∈ m ^ n ↔ x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
    intro n x
    rw [← Ideal.mem_under, IsLocalization.AtPrime.under_maximalIdeal_pow
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal]
  have h1 : ∀ n, ∀ s ∈ 𝒜 n, φ s ∈ m ^ n := by
    intro n s hs
    rw [hmem, ← DirectSum.decompose_of_mem_same 𝒜 hs]
    exact hsam_component_mem hS s n
  have h2 : ∀ n, ∀ b ∈ m ^ n, ∃ s ∈ 𝒜 n, b - φ s ∈ m ^ (n + 1) := by
    intro n b hb
    obtain ⟨x, hx⟩ := hsam_local_approx (HomogeneousIdeal.irrelevant 𝒜).toIdeal (n + 1) b
    have hx' : x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
      have h3 := sub_mem hb (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      rw [sub_sub_cancel] at h3
      exact (hmem n x).mp h3
    refine ⟨DirectSum.decompose 𝒜 x n, (DirectSum.decompose 𝒜 x n).2, ?_⟩
    have h4 : x - DirectSum.decompose 𝒜 x n ∈
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ (n + 1) := by
      refine hsam_mem_irrelevant_pow hS fun i hi => ?_
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hsam_component_zero hx' hi,
          DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 x n).2 hi.ne', sub_zero]
      · rw [DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x i).2, sub_self]
    have h5 := add_mem hx ((hmem _ _).mpr h4)
    rwa [map_sub, sub_add_sub_cancel] at h5
  refine ⟨hmax, fun n => ⟨(IsLocalization.AtPrime.equivQuotMaximalIdealPow _ _ n).symm⟩,
    RingEquiv.ofBijective (hsamToGraded 𝒜 φ h1) ⟨?_, hsam_toGraded_surjective 𝒜 φ h1 h2⟩,
    fun n s hs => ⟨h1 n s hs, hsam_toGraded_homog 𝒜 φ h1 hs (h1 n s hs)⟩⟩
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 s]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h3 := hsam_component_zero
    ((hmem _ _).mp ((hsam_toGraded_eq_zero 𝒜 φ h1).mp hs n)) (Nat.lt_succ_self n)
  rwa [DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 s n).2] at h3

end Vertex

section LowestForm

open MvPolynomial (homogeneousComponent homogeneousSubmodule idealOfVars)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {r : ℕ}

theorem hsam_decompose_poly (p : MvPolynomial (Fin r) k) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin r) k) p n : MvPolynomial (Fin r) k) =
      homogeneousComponent n p :=
  MvPolynomial.decomposition.decompose'_apply p n

theorem hsam_homog_mem {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p ∈ homogeneousSubmodule (Fin r) k n) : p ∈ idealOfVars (Fin r) k ^ n := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  exact fun x hx => MvPolynomial.IsHomogeneous.coeff_eq_zero hp (by omega)

theorem hsam_homog_eq_zero {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p ∈ homogeneousSubmodule (Fin r) k n) (hp' : p ∈ idealOfVars (Fin r) k ^ (n + 1)) :
    p = 0 := by
  refine MvPolynomial.ext _ _ fun x => ?_
  change _ = (0 : k)
  by_cases hx : x.degree = n
  · exact (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp hp' x (by omega)
  · exact MvPolynomial.IsHomogeneous.coeff_eq_zero hp hx

theorem hsam_homog_dvd {s n : ℕ} {f g c : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1))
    (hg : g ∈ homogeneousSubmodule (Fin r) k n) (h : g - c * f ∈ idealOfVars (Fin r) k ^ (n + 1)) :
    homogeneousComponent s f ∣ g := by
  rcases lt_or_ge n s with hn | hn
  · have h1 := add_mem h (Ideal.mul_mem_left _ c (Ideal.pow_le_pow_right hn hf))
    rw [sub_add_cancel] at h1
    rw [hsam_homog_eq_zero hg h1]
    exact dvd_zero _
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : c * f ∈ idealOfVars (Fin r) k ^ (t + s) := by
      have h2 := sub_mem (hsam_homog_mem hg) (Ideal.pow_le_pow_right (Nat.le_succ _) h)
      rwa [sub_sub_cancel] at h2
    have hc := hsam_mem_pow_of_mul hf hf' h1
    rw [Nat.add_sub_cancel] at hc
    have hC := hsam_sub_component hc
    have hF := hsam_sub_component hf
    have h2 := Ideal.mul_mem_mul hC hf
    have h3 := Ideal.mul_mem_mul (hsam_homog_mem (MvPolynomial.homogeneousComponent_mem t c)) hF
    rw [← pow_add] at h2 h3
    have h4 := add_mem (add_mem h (Ideal.pow_le_pow_right (show t + s + 1 ≤ t + 1 + s by omega) h2))
      (Ideal.pow_le_pow_right (show t + s + 1 ≤ t + (s + 1) by omega) h3)
    have h5 : g - homogeneousComponent t c * homogeneousComponent s f = 0 := by
      refine hsam_homog_eq_zero (n := t + s) (sub_mem hg ?_) ?_
      · exact (MvPolynomial.homogeneousComponent_isHomogeneous t c).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous s f)
      · convert h4 using 1
        ring
    exact ⟨homogeneousComponent t c, by rw [mul_comm]; exact sub_eq_zero.mp h5⟩

 

@[book "lem:hsam-lowest-form"]
theorem hsam_lowest_form {s : ℕ} (hs : 1 ≤ s) {f : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1)) :
    ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}),
      ∃ e : (MvPolynomial (Fin r) k ⧸ Ideal.span {homogeneousComponent s f}) ≃+*
          hsamGraded (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})),
        ∀ (n : ℕ) (p : MvPolynomial (Fin r) k), p.IsHomogeneous n →
          ∃ hp, e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
            ⟨monomial n (Ideal.Quotient.mk _ (algebraMap _ (HsamAffine k r) p)),
              reesAlgebra.monomial_mem.mpr hp⟩ := by
  have hloc := hsam_hypersurface_local hs hf
  let F := algebraMap _ (HsamAffine k r) f
  let M := IsLocalRing.maximalIdeal (HsamAffine k r)
  let m := IsLocalRing.maximalIdeal (HsamAffine k r ⧸ Ideal.span {F})
  let π := Ideal.Quotient.mk (Ideal.span {F})
  let φ : MvPolynomial (Fin r) k →+* HsamAffine k r ⧸ Ideal.span {F} :=
    π.comp (algebraMap _ (HsamAffine k r))
  have hm : ∀ n, m ^ n = (M ^ n).map π := by
    intro n
    rw [Ideal.map_pow]
    exact congrArg (· ^ n)
      (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have h1 : ∀ n, ∀ p ∈ homogeneousSubmodule (Fin r) k n, φ p ∈ m ^ n := by
    intro n p hp
    rw [hm]
    exact Ideal.mem_map_of_mem π (hsam_algebraMap_mem.mpr (hsam_homog_mem hp))
  have h2 : ∀ n, ∀ b ∈ m ^ n, ∃ p ∈ homogeneousSubmodule (Fin r) k n,
      b - φ p ∈ m ^ (n + 1) := by
    intro n b hb
    rw [hm] at hb
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hb
    obtain ⟨x, hx⟩ := hsam_local_approx (idealOfVars (Fin r) k) (n + 1) a
    have hx' : x ∈ idealOfVars (Fin r) k ^ n := by
      have h3 := sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      rw [sub_sub_cancel] at h3
      exact hsam_algebraMap_mem.mp h3
    refine ⟨homogeneousComponent n x, MvPolynomial.homogeneousComponent_mem n x, ?_⟩
    have h5 := add_mem hx (hsam_algebraMap_mem.mpr (hsam_sub_component hx'))
    rw [map_sub, sub_add_sub_cancel] at h5
    rw [hm]
    have h6 := Ideal.mem_map_of_mem π h5
    rwa [map_sub] at h6
  have hker : RingHom.ker (hsamToGraded (homogeneousSubmodule (Fin r) k) φ h1) =
      Ideal.span {homogeneousComponent s f} := by
    refine le_antisymm (fun p hp => ?_) ?_
    · classical
      rw [← MvPolynomial.sum_homogeneousComponent p]
      refine Ideal.sum_mem _ fun n _ => Ideal.mem_span_singleton.mpr ?_
      have h3 := (hsam_toGraded_eq_zero _ φ h1).mp hp n
      rw [hsam_decompose_poly, hm] at h3
      obtain ⟨a, ha, h4⟩ :=
        (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h3
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h4)
      obtain ⟨c', hc'⟩ := hsam_local_approx (idealOfVars (Fin r) k) (n + 1) c
      refine hsam_homog_dvd (c := -c') hf hf' (MvPolynomial.homogeneousComponent_mem n p)
        (hsam_algebraMap_mem.mp ?_)
      have h5 := sub_mem ha (Ideal.mul_mem_right F _ hc')
      convert h5 using 1
      rw [map_sub, map_mul, map_neg, sub_mul, hc]
      ring
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hsam_toGraded_eq_zero]
      intro n
      have h3 := MvPolynomial.homogeneousComponent_mem (R := k) s f
      by_cases hn : s = n
      · subst hn
        rw [DirectSum.decompose_of_mem_same _ h3, hm]
        have h4 := Ideal.mem_map_of_mem π (hsam_algebraMap_mem.mpr (hsam_sub_component hf))
        have h5 : π (algebraMap _ (HsamAffine k r) f) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
        rw [map_sub, map_sub, h5, zero_sub] at h4
        exact neg_mem_iff.mp h4
      · rw [DirectSum.decompose_of_mem_ne _ h3 hn, map_zero]
        exact zero_mem _
  refine ⟨hloc, (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (hsam_toGraded_surjective _ φ h1 h2)), fun n p hp => ⟨h1 n p hp, ?_⟩⟩
  exact hsam_toGraded_homog _ φ h1 hp (h1 n p hp)

end LowestForm

end Math3.A7
```
-/

/-!
## A7 Chapter 10: Valuation rings, discrete valuation rings and Dedekind domains

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch10ValuationsDedekind.lean) · 32 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 10 of A7 Commutative Algebra. A valuation ring of a field `K` is Mathlib's
`ValuationSubring K`, a discrete valuation ring is `IsDiscreteValuationRing`, a Dedekind domain is
`IsDedekindDomain`, and a fractional ideal is `FractionalIdeal`. A valuation of the book is
`DedeValuation`, which is Mathlib's `AddValuation` with values in an ordered abelian group with the
element `∞` added.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Math3.A7.Ch01PrimeSpectrum

 

namespace Math3.A7

universe u v w

 

 

@[book "def:dede-valuation-ring"]
abbrev DedeValuationRing (K : Type u) [Field K] : Type u := ValuationSubring K

 
theorem dede_valuation_ring_iff {K : Type u} [Field K] (V : Subring K) :
    (∃ W : DedeValuationRing K, W.toSubring = V) ↔ ∀ α : K, α ≠ 0 → α ∈ V ∨ α⁻¹ ∈ V := by
  constructor
  · rintro ⟨W, rfl⟩ α -
    exact W.mem_or_inv_mem α
  · intro h
    refine ⟨ValuationSubring.ofSubring V fun x => ?_, rfl⟩
    by_cases hx : x = 0
    · exact Or.inl (hx ▸ V.zero_mem)
    · exact h x hx

 

@[book "prop:dede-valuation-local"]
theorem dede_valuation_local {K : Type u} [Field K] (V : DedeValuationRing K) :
    (∀ I J : Ideal V, I ≤ J ∨ J ≤ I) ∧ IsLocalRing V ∧
      (∀ I : Ideal V, I.FG → I.IsPrincipal) ∧ IsIntegrallyClosed V :=
  ⟨fun I J => (ValuationRing.iff_ideal_total.mp inferInstance).total I J, inferInstance,
    fun I hI => IsBezout.isPrincipal_of_FG I hI, inferInstance⟩

 

 

@[book "def:dede-valuation"]
abbrev DedeValuation (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : Type (max u v) :=
  AddValuation K (WithTop Γ)

section Valuation

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : DedeValuation K Γ)

 
noncomputable def dedeVal (α : Kˣ) : Γ :=
  (v (α : K)).untop ((AddValuation.ne_top_iff v).mpr α.ne_zero)

private theorem dede_coe_val (α : Kˣ) : ((dedeVal v α : Γ) : WithTop Γ) = v (α : K) :=
  WithTop.coe_untop _ _

private theorem dede_val_mul (α β : Kˣ) : dedeVal v (α * β) = dedeVal v α + dedeVal v β := by
  rw [← WithTop.coe_eq_coe, WithTop.coe_add, dede_coe_val, dede_coe_val, dede_coe_val,
    Units.val_mul, AddValuation.map_mul]

 
@[book "def:dede-valuation"]
noncomputable def dedeValueGroup : AddSubgroup Γ :=
  (AddMonoidHom.mk' (fun α : Additive Kˣ => dedeVal v α.toMul)
    fun α β => dede_val_mul v α.toMul β.toMul).range

private theorem dede_mem_valueGroup (γ : Γ) : γ ∈ dedeValueGroup v ↔ ∃ α : Kˣ, dedeVal v α = γ :=
  Iff.rfl

 
@[book "def:dede-valuation"]
def DedeDiscrete (v : DedeValuation K ℤ) : Prop := dedeValueGroup v = ⊤

 
noncomputable def DedeValuation.mk' (f : Kˣ → Γ) (hm : ∀ α β, f (α * β) = f α + f β)
    (ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ) : DedeValuation K Γ := by
  classical
  exact AddValuation.of (fun x => if h : x = 0 then ⊤ else (f (Units.mk0 x h) : WithTop Γ))
    (dite_eq_left rfl) (by
      have h1 : f 1 = 0 := by simpa using hm 1 1
      have h2 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
      rw [dite_eq_right one_ne_zero, h2, h1, WithTop.coe_zero])
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right hxy, ← WithTop.coe_min,
        WithTop.coe_le_coe]
      exact ha _ _ _ rfl)
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right (mul_ne_zero hx hy), ← WithTop.coe_add,
        ← hm]
      congr 2
      ext
      rfl)

private theorem dede_mk'_apply (f : Kˣ → Γ) (hm : ∀ α β, f (α * β) = f α + f β)
    (ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ) (α : Kˣ) :
    DedeValuation.mk' f hm ha (α : K) = f α := by
  classical
  rw [DedeValuation.mk', AddValuation.of_apply, dite_eq_right α.ne_zero]
  congr 2
  ext
  rfl

 
def dedeRing : DedeValuationRing K where
  carrier := { α | 0 ≤ v α }
  mul_mem' ha hb := by
    rw [Set.mem_ofPred_eq, AddValuation.map_mul]
    exact add_nonneg ha hb
  one_mem' := (AddValuation.map_one v).ge
  add_mem' ha hb := AddValuation.map_le_add v ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq, AddValuation.map_zero]
    exact le_top
  neg_mem' {a} ha := by
    change 0 ≤ v (-a)
    rw [AddValuation.map_neg]
    exact ha
  mem_or_inv_mem' α := by
    by_cases h : α = 0
    · refine Or.inl ?_
      rw [h, Set.mem_ofPred_eq, AddValuation.map_zero]
      exact le_top
    · have h1 := dede_val_mul v (Units.mk0 α h) (Units.mk0 α h)⁻¹
      have h2 : dedeVal v (1 : Kˣ) = 0 := by simpa using dede_val_mul v 1 1
      rw [mul_inv_cancel, h2] at h1
      rcases le_total 0 (dedeVal v (Units.mk0 α h)) with h3 | h3
      · refine Or.inl ?_
        have h4 := WithTop.coe_le_coe.mpr h3
        rwa [dede_coe_val] at h4
      · refine Or.inr ?_
        have h4 : 0 ≤ dedeVal v (Units.mk0 α h)⁻¹ := by
          rw [← neg_eq_of_add_eq_zero_right h1.symm]
          exact neg_nonneg.mpr h3
        have h5 := WithTop.coe_le_coe.mpr h4
        rwa [dede_coe_val] at h5

private theorem dede_mem_ring (α : K) : α ∈ dedeRing v ↔ 0 ≤ v α := Iff.rfl

private theorem dede_unit_mem_ring (α : Kˣ) : (α : K) ∈ dedeRing v ↔ 0 ≤ dedeVal v α := by
  rw [dede_mem_ring, ← dede_coe_val, ← WithTop.coe_zero, WithTop.coe_le_coe]

private theorem dede_val_one : dedeVal v 1 = 0 := by simpa using dede_val_mul v 1 1

private theorem dede_val_inv (α : Kˣ) : dedeVal v α⁻¹ = -dedeVal v α := by
  have h1 := dede_val_mul v α α⁻¹
  rw [mul_inv_cancel, dede_val_one] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

private theorem dede_isUnit_iff (a : dedeRing v) : IsUnit a ↔ v (a : K) = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have h1 : v (a : K) + v (b : K) = 0 := by
      rw [← AddValuation.map_mul, ← AddValuation.map_one v]
      exact congrArg (fun x : dedeRing v => v (x : K)) hb
    exact (add_eq_zero_iff_of_nonneg a.2 b.2).mp h1 |>.1
  · intro h
    have h0 : (a : K) ≠ 0 := fun h0 => by simp [h0] at h
    have h1 : dedeVal v (Units.mk0 (a : K) h0) = 0 := by
      rw [← WithTop.coe_eq_coe, dede_coe_val]
      exact h
    have h2 : (a : K)⁻¹ ∈ dedeRing v := by
      have h3 := dede_unit_mem_ring v (Units.mk0 (a : K) h0)⁻¹
      rw [dede_val_inv, h1, neg_zero] at h3
      exact h3.mpr le_rfl
    exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ h0))

 
theorem dede_val_le_iff (α β : Kˣ) :
    dedeVal v α ≤ dedeVal v β ↔ (β : K) / α ∈ dedeRing v := by
  have h1 : (β : K) / α = ((β * α⁻¹ : Kˣ) : K) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rw [h1, dede_unit_mem_ring, dede_val_mul, dede_val_inv, ← sub_eq_add_neg, sub_nonneg]

end Valuation

 
theorem dede_quotient_order {K : Type u} [Field K] (V : DedeValuationRing K) :
    ∃ (_ : LinearOrder (Kˣ ⧸ V.unitGroup)) (_ : IsOrderedMonoid (Kˣ ⧸ V.unitGroup)),
      ∀ α β : Kˣ, (α : Kˣ ⧸ V.unitGroup) ≤ β ↔ (β : K) / α ∈ V := by
  classical
  have hu : ∀ a : Kˣ, a ∈ V.unitGroup ↔ (a : K) ∈ V ∧ (a : K)⁻¹ ∈ V := by
    intro a
    rw [ValuationSubring.mem_unitGroup_iff]
    have h1 := V.valuation_le_one_iff (a : K)
    have h2 := V.valuation_le_one_iff (a : K)⁻¹
    rw [← h1, ← h2, map_inv₀]
    have h0 : V.valuation (a : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
    constructor
    · intro h
      rw [h]
      simp
    · rintro ⟨h3, h4⟩
      exact le_antisymm h3 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h4)
  let r : Kˣ → Kˣ → Prop := fun α β => (β : K) / α ∈ V
  have hr : ∀ a₁ b₁ a₂ b₂ : Kˣ, a₁⁻¹ * a₂ ∈ V.unitGroup → b₁⁻¹ * b₂ ∈ V.unitGroup →
      r a₁ b₁ → r a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha hb h
    rw [hu] at ha hb
    have h1 := V.mul_mem _ _ (V.mul_mem _ _ h ha.2) hb.1
    change (b₂ : K) / a₂ ∈ V
    convert h1 using 1
    have e1 := a₁.ne_zero
    have e2 := a₂.ne_zero
    have e3 := b₁.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  let le : (Kˣ ⧸ V.unitGroup) → (Kˣ ⧸ V.unitGroup) → Prop := fun x y =>
    Quotient.liftOn₂' x y r fun a₁ b₁ a₂ b₂ ha hb => propext
      ⟨hr _ _ _ _ (QuotientGroup.leftRel_apply.mp ha) (QuotientGroup.leftRel_apply.mp hb),
        hr _ _ _ _ (QuotientGroup.leftRel_apply.mp (Setoid.symm' _ ha))
          (QuotientGroup.leftRel_apply.mp (Setoid.symm' _ hb))⟩
  let ord : LinearOrder (Kˣ ⧸ V.unitGroup) :=
    { le := le
      le_refl := by
        rintro ⟨a⟩
        change (a : K) / a ∈ V
        rw [div_self a.ne_zero]
        exact V.one_mem
      le_trans := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h1 h2
        change (c : K) / a ∈ V
        have h3 := V.mul_mem _ _ h2 h1
        rwa [div_mul_div_cancel₀ b.ne_zero] at h3
      le_antisymm := by
        rintro ⟨a⟩ ⟨b⟩ h1 h2
        refine QuotientGroup.eq.mpr ((hu _).mpr ⟨?_, ?_⟩)
        · rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_div]
          exact h1
        · rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_div, inv_div]
          exact h2
      le_total := by
        rintro ⟨a⟩ ⟨b⟩
        change (b : K) / a ∈ V ∨ (a : K) / b ∈ V
        rw [← inv_div (b : K)]
        exact V.mem_or_inv_mem _
      toDecidableLE := Classical.decRel _ }
  refine ⟨ord, { mul_le_mul_left := ?_ }, fun α β => Iff.rfl⟩
  rintro ⟨a⟩ ⟨b⟩ h ⟨c⟩
  change ((b * c : Kˣ) : K) / (a * c : Kˣ) ∈ V
  rw [Units.val_mul, Units.val_mul, mul_div_mul_right _ _ c.ne_zero]
  exact h

 

@[book "prop:dede-value-group"]
theorem dede_value_group {K : Type u} [Field K] :
    (∀ {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (v : DedeValuation K Γ), (∀ α : K, α ∈ dedeRing v ↔ 0 ≤ v α) ∧
        (∀ a : dedeRing v, IsUnit a ↔ v (a : K) = 0) ∧
        ∀ a : dedeRing v, a ∈ IsLocalRing.maximalIdeal (dedeRing v) ↔ 0 < v (a : K)) ∧
      (∀ V : DedeValuationRing K, ∃ (_ : LinearOrder (Kˣ ⧸ V.unitGroup))
        (_ : IsOrderedMonoid (Kˣ ⧸ V.unitGroup)),
        (∀ α β : Kˣ, (α : Kˣ ⧸ V.unitGroup) ≤ β ↔ (β : K) / α ∈ V) ∧
          ∃ v : DedeValuation K (Additive (Kˣ ⧸ V.unitGroup)),
            (∀ α : Kˣ, dedeVal v α = Additive.ofMul (α : Kˣ ⧸ V.unitGroup)) ∧ dedeRing v = V) ∧
      ∀ {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {Γ' : Type w}
        [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] (v : DedeValuation K Γ)
        (v' : DedeValuation K Γ'), dedeRing v = dedeRing v' →
          ∃ φ : dedeValueGroup v ≃+o dedeValueGroup v',
            ∀ α : Kˣ, (φ ⟨dedeVal v α, α, rfl⟩ : Γ') = dedeVal v' α := by
  refine ⟨fun v => ⟨fun α => Iff.rfl, dede_isUnit_iff v, fun a => ?_⟩, fun V => ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dede_isUnit_iff]
    exact ⟨fun h => lt_of_le_of_ne a.2 (Ne.symm h), fun h => h.ne'⟩
  · obtain ⟨ord, hord, h⟩ := dede_quotient_order V
    refine ⟨ord, hord, h, ?_⟩
    let f : Kˣ → Additive (Kˣ ⧸ V.unitGroup) := fun α => Additive.ofMul (α : Kˣ ⧸ V.unitGroup)
    have hm : ∀ α β, f (α * β) = f α + f β := fun α β => rfl
    have ha : ∀ α β γ : Kˣ, (γ : K) = α + β → min (f α) (f β) ≤ f γ := by
      intro α β γ hγ
      rw [min_le_iff]
      rcases le_total (α : Kˣ ⧸ V.unitGroup) (β : Kˣ ⧸ V.unitGroup) with h1 | h1
      · refine Or.inl ((h α γ).mpr ?_)
        rw [hγ, add_div, div_self α.ne_zero]
        exact V.add_mem _ _ V.one_mem ((h _ _).mp h1)
      · refine Or.inr ((h β γ).mpr ?_)
        rw [hγ, add_div, div_self β.ne_zero]
        exact V.add_mem _ _ ((h _ _).mp h1) V.one_mem
    have hv : ∀ α : Kˣ, dedeVal (DedeValuation.mk' f hm ha) α = f α := fun α => by
      rw [← WithTop.coe_eq_coe, dede_coe_val, dede_mk'_apply]
    refine ⟨DedeValuation.mk' f hm ha, hv, ?_⟩
    ext x
    by_cases hx : x = 0
    · rw [hx]
      exact ⟨fun _ => V.zero_mem, fun _ => ValuationSubring.zero_mem _⟩
    · have h1 := dede_unit_mem_ring (DedeValuation.mk' f hm ha) (Units.mk0 x hx)
      rw [hv] at h1
      refine h1.trans ?_
      have h2 := h 1 (Units.mk0 x hx)
      rw [Units.val_one, div_one] at h2
      exact h2
  · intro Γ _ _ _ Γ' _ _ _ v v' hvv
    have hle : ∀ α β : Kˣ, dedeVal v α ≤ dedeVal v β ↔ dedeVal v' α ≤ dedeVal v' β := by
      intro α β
      rw [dede_val_le_iff, dede_val_le_iff, hvv]
    have heq : ∀ α β : Kˣ, dedeVal v α = dedeVal v β ↔ dedeVal v' α = dedeVal v' β := by
      intro α β
      rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
    have hs : ∀ x : dedeValueGroup v, ∃ α : Kˣ, dedeVal v α = x := fun x => x.2
    have hs' : ∀ x : dedeValueGroup v', ∃ α : Kˣ, dedeVal v' α = x := fun x => x.2
    choose s hs using hs
    choose s' hs' using hs'
    let φ : dedeValueGroup v ≃ dedeValueGroup v' :=
      { toFun := fun x => ⟨dedeVal v' (s x), s x, rfl⟩
        invFun := fun x => ⟨dedeVal v (s' x), s' x, rfl⟩
        left_inv := fun x => Subtype.ext (by
          rw [← hs x, heq, hs'])
        right_inv := fun x => Subtype.ext (by
          rw [← hs' x, ← heq, hs]) }
    have hφ : ∀ α : Kˣ, (φ ⟨dedeVal v α, α, rfl⟩ : Γ') = dedeVal v' α := fun α =>
      (heq _ _).mp (hs ⟨dedeVal v α, α, rfl⟩)
    refine ⟨{ φ with
      map_add' := ?_
      map_le_map_iff' := ?_ }, hφ⟩
    · rintro ⟨_, (α : Kˣ), rfl⟩ ⟨_, (β : Kˣ), rfl⟩
      refine Subtype.ext ?_
      have h1 : (⟨dedeVal v (α * β), α * β, rfl⟩ : dedeValueGroup v) =
          ⟨dedeVal v α, α, rfl⟩ + ⟨dedeVal v β, β, rfl⟩ := Subtype.ext (dede_val_mul v α β)
      have h2 := hφ (α * β)
      rw [h1, dede_val_mul, ← hφ α, ← hφ β] at h2
      exact h2
    · rintro ⟨_, (α : Kˣ), rfl⟩ ⟨_, (β : Kˣ), rfl⟩
      have h1 := hle α β
      rw [← hφ α, ← hφ β] at h1
      exact h1.symm

 

 

@[book "thm:dede-existence"]
theorem dede_existence {K : Type u} [Field K] (A : Subring K) [IsLocalRing A] :
    ∃ (V : DedeValuationRing K) (h : A ≤ V.toSubring), ∀ a : A,
      (⟨a, h a.2⟩ : V) ∈ IsLocalRing.maximalIdeal V ↔ a ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨V, h, hl⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk A)
  refine ⟨V, h, fun a => not_congr ⟨fun ha => hl.map_nonunit a ha, fun ha => ?_⟩⟩
  exact ha.map (Subring.inclusion h)

 

@[book "cor:dede-intersection"]
theorem dede_intersection {K : Type u} [Field K] (A : Subring K) :
    (integralClosure A K : Set K) =
      ⋂ (V : DedeValuationRing K) (_ : A ≤ V.toSubring), (V : Set K) := by
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_integralClosure_iff]
  constructor
  · intro hx V hV
    let _ : Algebra A V := (Subring.inclusion hV).toAlgebra
    have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
    exact hy ▸ y.2
  · intro h
    have h1 := iInf_valuationSubring_superset (s := (A : Set K))
    rw [Subring.closure_eq] at h1
    have h2 : x ∈ (integralClosure A K).toSubring := by
      rw [← h1, Subring.mem_iInf]
      exact fun V => h V.1 V.2
    exact h2

 

section Adic

open IsDedekindDomain

variable {A : Type u} [CommRing A] [IsDedekindDomain A] (p : HeightOneSpectrum A)
  (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]

 

noncomputable def dedeAdic : DedeValuation K ℤ :=
  DedeValuation.mk' (fun α => -WithZero.log (p.valuation K (α : K)))
    (fun α β => by
      have h (γ : Kˣ) : p.valuation K (γ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr γ.ne_zero
      rw [Units.val_mul, map_mul, WithZero.log_mul (h α) (h β), neg_add])
    fun α β γ hγ => by
      have h (γ : Kˣ) : p.valuation K (γ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr γ.ne_zero
      have h1 : p.valuation K (γ : K) ≤ max (p.valuation K (α : K)) (p.valuation K (β : K)) := by
        rw [hγ]
        exact Valuation.map_add _ _ _
      rw [min_le_iff, neg_le_neg_iff, neg_le_neg_iff, WithZero.log_le_log (h _) (h _),
        WithZero.log_le_log (h _) (h _)]
      exact le_max_iff.mp h1

private theorem dede_adic_apply (α : Kˣ) :
    dedeAdic p K (α : K) = ((-WithZero.log (p.valuation K (α : K)) : ℤ) : WithTop ℤ) :=
  dede_mk'_apply _ _ _ α

private theorem dede_adic_val (α : Kˣ) :
    dedeVal (dedeAdic p K) α = -WithZero.log (p.valuation K (α : K)) := by
  rw [← WithTop.coe_eq_coe, dede_coe_val, dede_adic_apply]

private theorem dede_adic_nonneg (α : K) : 0 ≤ dedeAdic p K α ↔ p.valuation K α ≤ 1 := by
  by_cases hα : α = 0
  · simp [hα]
  · have h : p.valuation K α ≠ 0 := (Valuation.ne_zero_iff _).mpr hα
    have h1 := dede_adic_apply p K (Units.mk0 α hα)
    rw [Units.val_mk0] at h1
    rw [h1, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg, ← WithZero.log_one,
      WithZero.log_le_log h one_ne_zero]

 
theorem dede_adic_discrete : DedeDiscrete (dedeAdic p K) := by
  rw [DedeDiscrete, eq_top_iff]
  intro n _
  obtain ⟨α, hα⟩ := p.valuation_surjective K (WithZero.exp (-n))
  have h0 : α ≠ 0 := by
    rw [← Valuation.ne_zero_iff (p.valuation K), hα]
    exact WithZero.exp_ne_zero
  refine ⟨Additive.ofMul (Units.mk0 α h0), ?_⟩
  change dedeVal _ (Units.mk0 α h0) = n
  rw [dede_adic_val, Units.val_mk0, hα, WithZero.log_exp, neg_neg]

end Adic

 

@[book "def:dede-dvr"]
abbrev DedeDVR (A : Type u) [CommRing A] [IsDomain A] : Prop := IsDiscreteValuationRing A

 

theorem dede_dvr_iff (A : Type u) [CommRing A] [IsDomain A] (K : Type v) [Field K] [Algebra A K]
    [IsFractionRing A K] :
    DedeDVR A ↔ ∃ v : DedeValuation K ℤ, DedeDiscrete v ∧
      ∀ α : K, α ∈ dedeRing v ↔ α ∈ (algebraMap A K).range := by
  constructor
  · intro _
    let p : IsDedekindDomain.HeightOneSpectrum A :=
      ⟨IsLocalRing.maximalIdeal A, inferInstance, IsDiscreteValuationRing.not_a_field A⟩
    refine ⟨dedeAdic p K, dede_adic_discrete p K, fun α => ?_⟩
    rw [dede_mem_ring, dede_adic_nonneg]
    constructor
    · intro h
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K α fun q => ?_
      have hq : q = p := by
        ext1
        exact IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal q.ne_bot)
      rwa [hq]
    · rintro ⟨a, rfl⟩
      exact p.valuation_le_one a
  · rintro ⟨v, hv, h⟩
    have hinj := IsFractionRing.injective A K
    have hnn (a : A) : 0 ≤ v (algebraMap A K a) := (h _).mpr ⟨a, rfl⟩
    have hunit : ∀ a : A, v (algebraMap A K a) = 0 → IsUnit a := by
      intro a ha
      have h0 : algebraMap A K a ≠ 0 := fun h0 => by simp [h0] at ha
      have h1 : dedeVal v (Units.mk0 _ h0) = 0 := by
        rw [← WithTop.coe_eq_coe, dede_coe_val]
        exact ha
      have h2 := dede_unit_mem_ring v (Units.mk0 _ h0)⁻¹
      rw [dede_val_inv, h1, neg_zero] at h2
      obtain ⟨b, hb⟩ := (h _).mp (h2.mpr le_rfl)
      refine IsUnit.of_mul_eq_one b (hinj ?_)
      rw [map_mul, hb, map_one, Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ h0]
    obtain ⟨π, hπ⟩ : ∃ π : Kˣ, dedeVal v π = 1 := by
      have h1 : (1 : ℤ) ∈ dedeValueGroup v := by
        rw [hv]
        trivial
      exact h1
    have hπ' : v (π : K) = 1 := by
      rw [← dede_coe_val, hπ, WithTop.coe_one]
    obtain ⟨p, hp⟩ := (h π).mp ((dede_unit_mem_ring v π).mpr (by rw [hπ]; exact zero_le_one))
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, ⟨?_, ?_⟩, ?_⟩
    · intro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : v (algebraMap A K p) + v (algebraMap A K b) = 0 := by
        rw [← AddValuation.map_mul, ← map_mul, hb, map_one, AddValuation.map_one]
      have h2 := (add_eq_zero_iff_of_nonneg (hnn p) (hnn b)).mp h1 |>.1
      rw [hp, hπ'] at h2
      exact one_ne_zero h2
    · intro a b hab
      have ha0 : algebraMap A K a ≠ 0 := by
        intro h0
        apply π.ne_zero
        rw [← hp, hab, map_mul, h0, zero_mul]
      have hb0 : algebraMap A K b ≠ 0 := by
        intro h0
        apply π.ne_zero
        rw [← hp, hab, map_mul, h0, mul_zero]
      have h1 : dedeVal v (Units.mk0 _ ha0) + dedeVal v (Units.mk0 _ hb0) = 1 := by
        rw [← dede_val_mul, ← hπ]
        congr 1
        ext
        rw [Units.val_mul, Units.val_mk0, Units.val_mk0, ← map_mul, ← hab, hp]
      have h2 := (dede_unit_mem_ring v (Units.mk0 _ ha0)).mp (hnn a)
      have h3 := (dede_unit_mem_ring v (Units.mk0 _ hb0)).mp (hnn b)
      have h4 : dedeVal v (Units.mk0 _ ha0) = 0 ∨ dedeVal v (Units.mk0 _ hb0) = 0 := by omega
      refine h4.imp (fun h5 => hunit a ?_) fun h5 => hunit b ?_
      · have h6 := dede_coe_val v (Units.mk0 _ ha0)
        rw [h5] at h6
        exact h6.symm
      · have h6 := dede_coe_val v (Units.mk0 _ hb0)
        rw [h5] at h6
        exact h6.symm
    · intro x hx
      have hx0 : algebraMap A K x ≠ 0 := fun h0 => hx (hinj (by rw [h0, map_zero]))
      have h2 := (dede_unit_mem_ring v (Units.mk0 _ hx0)).mp (hnn x)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h2
      have h3 : dedeVal v (π ^ n) = n := by
        clear hn
        induction n with
        | zero => simp [dede_val_one]
        | succ n ih => rw [pow_succ, dede_val_mul, ih, hπ, Nat.cast_succ]
      have h4 : dedeVal v (Units.mk0 _ hx0 * (π ^ n)⁻¹) = 0 := by
        rw [dede_val_mul, dede_val_inv, h3, hn]
        exact add_neg_cancel _
      obtain ⟨u, hu⟩ := (h _).mp ((dede_unit_mem_ring v _).mpr h4.ge)
      have hu1 : IsUnit u := by
        refine hunit u ?_
        rw [hu, ← dede_coe_val, h4, WithTop.coe_zero]
      refine ⟨n, hu1.unit, hinj ?_⟩
      rw [IsUnit.unit_spec, map_mul, map_pow, hu, hp, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp

 

@[book "def:dede-uniformizer"]
def DedeUniformizer {K : Type u} [Field K] (v : DedeValuation K ℤ) (π : dedeRing v) : Prop :=
  v (π : K) = 1

 

@[book "lem:dede-powers"]
theorem dede_powers {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (π : A) (hπ : π ≠ 0) (hm : IsLocalRing.maximalIdeal A = Ideal.span {π}) :
    (∀ a : A, a ≠ 0 → ∃! x : Aˣ × ℕ, a = x.1 * π ^ x.2) ∧
      (∀ n : ℕ, Ideal.span {π ^ n} = IsLocalRing.maximalIdeal A ^ n) ∧
      (∀ I : Ideal A, I ≠ ⊥ ↔ ∃ n : ℕ, I = IsLocalRing.maximalIdeal A ^ n) ∧
      Function.Injective fun n : ℕ => IsLocalRing.maximalIdeal A ^ n := by
  have hne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    rwa [hm, Ne, Ideal.span_singleton_eq_bot]
  have hf : ¬IsField A := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hne
  have hd : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hf).out 1 5).mpr (by
      rw [hm]
      exact ⟨⟨π, rfl⟩⟩)
  have hi : Irreducible π := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπ hm
  have hs : ∀ n : ℕ, Ideal.span {π ^ n} = IsLocalRing.maximalIdeal A ^ n := fun n => by
    rw [hm, Ideal.span_singleton_pow]
  refine ⟨fun a ha => ?_, hs, fun I => ⟨fun hI => ?_, ?_⟩, fun m n hmn => ?_⟩
  · obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
    refine ⟨(u, n), h, ?_⟩
    rintro ⟨u', n'⟩ h'
    have h1 := h'.symm.trans h
    exact Prod.ext (IsDiscreteValuationRing.unit_mul_pow_congr_unit hi _ _ _ _ h1)
      (IsDiscreteValuationRing.unit_mul_pow_congr_pow hi hi _ _ _ _ h1)
  · refine exists_maximalIdeal_pow_eq_of_principal A ?_ I hI
    rw [hm]
    exact ⟨⟨π, rfl⟩⟩
  · rintro ⟨n, rfl⟩
    exact pow_ne_zero n hne
  · obtain ⟨u, hu⟩ : Associated (π ^ m) (π ^ n) := by
      rw [← Ideal.span_singleton_eq_span_singleton, hs, hs]
      exact hmn
    refine IsDiscreteValuationRing.unit_mul_pow_congr_pow hi hi u 1 m n ?_
    rw [Units.val_one, one_mul, mul_comm, hu]

 

@[book "thm:dede-dvr"]
theorem dede_dvr {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (hA : prspDim A = 1) :
    List.TFAE [DedeDVR A, IsIntegrallyClosed A, (IsLocalRing.maximalIdeal A).IsPrincipal,
      ∀ I : Ideal A, I ≠ ⊥ → ∃ n : ℕ, I = IsLocalRing.maximalIdeal A ^ n] := by
  have hf : ¬IsField A := fun hf => by
    have h := ringKrullDim_eq_zero_of_isField hf
    rw [prspDim, h] at hA
    exact zero_ne_one hA
  have hdim := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    ((Ring.krullDimLE_iff (n := 1) (R := A)).mpr hA.le)
  have h := IsDiscreteValuationRing.TFAE A hf
  have h4 : DedeDVR A ↔ IsIntegrallyClosed A ∧ ∃! P : Ideal A, P ≠ ⊥ ∧ P.IsPrime := h.out 1 4
  tfae_have 1 ↔ 3 := h.out 1 5
  tfae_have 1 ↔ 4 := h.out 1 7
  tfae_have 1 → 2 := fun _ => inferInstance
  tfae_have 2 → 1 := fun hc => h4.mpr ⟨hc, IsLocalRing.maximalIdeal A,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hf, inferInstance⟩,
    fun P hP => IsLocalRing.eq_maximalIdeal (hdim P hP.1 hP.2)⟩
  tfae_finish

 

 

@[book "def:dede-dedekind"]
abbrev DedeDedekind (A : Type u) [CommRing A] : Prop := IsDedekindDomain A

 
theorem dede_dedekind_iff (A : Type u) [CommRing A] [IsDomain A] :
    DedeDedekind A ↔ IsNoetherianRing A ∧ IsIntegrallyClosed A ∧ prspDim A ≤ 1 := by
  have hdim : prspDim A ≤ 1 ↔ ∀ I : Ideal A, I ≠ ⊥ → I.IsPrime → I.IsMaximal :=
    (Ring.krullDimLE_iff (n := 1) (R := A)).symm.trans Ring.krullDimLE_one_iff_of_noZeroDivisors
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance, hdim.mpr fun I h1 h2 => h2.isMaximal h1⟩
  · rintro ⟨_, _, h3⟩
    have _ : Ring.DimensionLEOne A := ⟨fun h1 h2 => hdim.mp h3 _ h1 h2⟩
    have _ : IsDedekindRing A := { }
    exact { }

 

@[book "prop:dede-local"]
theorem dede_local {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] :
    DedeDedekind A ↔ ∀ (p : Ideal A) [p.IsPrime], p ≠ ⊥ → DedeDVR (Localization.AtPrime p) := by
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.trans ?_
  exact ⟨fun h p _ hp => h.2 p hp inferInstance, fun h => ⟨inferInstance, fun p hp _ => h p hp⟩⟩

 

@[book "prop:dede-closure"]
theorem dede_closure {A : Type u} [CommRing A] [IsDedekindDomain A] (K : Type v) [Field K]
    [Algebra A K] [IsFractionRing A K] (L : Type w) [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    DedeDedekind (integralClosure A L) ∧ IsFractionRing (integralClosure A L) L ∧
      Module.Finite A (integralClosure A L) :=
  ⟨integralClosure.isDedekindDomain A K L,
    integralClosure.isFractionRing_of_finite_extension K L,
    IsIntegralClosure.finite A K L (integralClosure A L)⟩

 

section Fractional

open scoped nonZeroDivisors
open IsDedekindDomain FractionalIdeal

 

@[book "def:dede-fractional"]
abbrev DedeFractional (A : Type u) [CommRing A] (K : Type v) [Field K] [Algebra A K] : Type v :=
  FractionalIdeal A⁰ K

 
theorem dede_fractional_iff {A : Type u} [CommRing A] [IsDomain A] {K : Type v} [Field K]
    [Algebra A K] (M : Submodule A K) :
    (∃ I : DedeFractional A K, (I : Submodule A K) = M) ↔
      ∃ a : A, a ≠ 0 ∧ ∀ x ∈ M, ∃ b : A, algebraMap A K b = a • x := by
  constructor
  · rintro ⟨I, rfl⟩
    obtain ⟨a, ha, h⟩ := I.2
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨M, a, mem_nonZeroDivisors_of_ne_zero ha, h⟩, rfl⟩

 
@[book "def:dede-fractional"]
def DedePrincipal {A : Type u} [CommRing A] {K : Type v} [Field K] [Algebra A K]
    [IsFractionRing A K] (I : DedeFractional A K) : Prop :=
  ∃ α : K, I = spanSingleton A⁰ α

 

@[book "def:dede-invertible"]
def DedeInvertible {A : Type u} [CommRing A] {K : Type v} [Field K] [Algebra A K]
    (I : DedeFractional A K) : Prop :=
  ∃ J : DedeFractional A K, I * J = 1

 

@[book "lem:dede-invertible"]
theorem dede_invertible_module {A : Type u} [CommRing A] [IsDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] (I : DedeFractional A K) (hI : DedeInvertible I) :
    Module.Finite A I ∧ Module.Projective A I := by
  obtain ⟨J, hJ⟩ := hI
  have h : IsUnit (I : Submodule A K) := by
    refine IsUnit.of_mul_eq_one (J : Submodule A K) ?_
    rw [← coeToSubmodule_mul, hJ, coeToSubmodule_one]
  exact ⟨Module.Finite.iff_fg.mpr (fg_of_isUnit I (IsUnit.of_mul_eq_one J hJ)),
    Submodule.projective_of_isUnit h⟩

 

@[book "thm:dede-invertible"]
theorem dede_invertible (A : Type u) [CommRing A] [IsDomain A] (K : Type v) [Field K] [Algebra A K]
    [IsFractionRing A K] :
    DedeDedekind A ↔ ∀ I : DedeFractional A K, I ≠ 0 → DedeInvertible I := by
  refine (isDedekindDomain_iff_mul_inv_cancel (K := K)).trans
    (forall_congr' fun I => imp_congr Iff.rfl ?_)
  exact mul_inv_cancel_iff K

section Dedekind

variable {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K] [Algebra A K]
  [IsFractionRing A K]

 
theorem dede_count_span (p : HeightOneSpectrum A) (α : Kˣ) :
    dedeVal (dedeAdic p K) α = count K p (spanSingleton A⁰ (α : K)) := by
  classical
  rw [dede_adic_val]
  obtain ⟨n, d, hα⟩ := IsLocalization.exists_mk'_eq A⁰ (α : K)
  have hd : (d : A) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hn : n ≠ 0 := by
    rintro rfl
    rw [IsLocalization.mk'_zero] at hα
    exact α.ne_zero hα.symm
  have h1 : spanSingleton A⁰ (α : K) =
      spanSingleton A⁰ ((algebraMap A K) d)⁻¹ * ((Ideal.span {n} : Ideal A) : FractionalIdeal A⁰ K)
      := by
    rw [coeIdeal_span_singleton, ← map_mul, ← hα, IsFractionRing.mk'_eq_div,
      div_eq_inv_mul]
  rw [count_well_defined K p (spanSingleton_ne_zero_iff.mpr α.ne_zero) h1, ← hα,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ hd, ← WithZero.exp_sub, WithZero.log_exp]
  ring

 

def dedeIdealValues (p : HeightOneSpectrum A) (I : DedeFractional A K) : Set ℤ :=
  { m | ∃ α : Kˣ, (α : K) ∈ I ∧ dedeVal (dedeAdic p K) α = m }

private theorem dede_count_le (p : HeightOneSpectrum A) {I : DedeFractional A K} {α : Kˣ}
    (hα : (α : K) ∈ I) : count K p I ≤ dedeVal (dedeAdic p K) α := by
  rw [dede_count_span]
  exact count_mono K p (spanSingleton_ne_zero_iff.mpr α.ne_zero)
    ((spanSingleton_le_iff_mem).mpr hα)

 

theorem dede_exists_count (s : Finset (HeightOneSpectrum A)) {I : DedeFractional A K}
    (hI : I ≠ 0) :
    ∃ α : Kˣ, (α : K) ∈ I ∧ ∀ p ∈ s, dedeVal (dedeAdic p K) α = count K p I := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff (I : Submodule A K)).mp
      (fun h => hI (coeToSubmodule_eq_bot.mp h))
    exact ⟨Units.mk0 x h0, hx, by simp⟩
  · have hp0 : ∀ p : HeightOneSpectrum A, (p.asIdeal : FractionalIdeal A⁰ K) ≠ 0 := fun p =>
      coeIdeal_ne_zero.mpr p.ne_bot
    let P : Ideal A := ∏ p ∈ s, p.asIdeal
    have hP : P ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun p _ => p.ne_bot
    have hPle : ∀ p ∈ s, P ≤ p.asIdeal := fun p hp =>
      Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp)
    have hle : ∀ p ∈ s, I * (P : FractionalIdeal A⁰ K) ≤ I * p.asIdeal := fun p hp =>
      mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr (hPle p hp)) I
    have hlt : ∀ p : HeightOneSpectrum A, ¬I ≤ I * p.asIdeal := fun p h => by
      have h1 := count_mono K p hI h
      rw [count_mul K p hI (hp0 p), count_self] at h1
      omega
    obtain ⟨x, hx⟩ := exists_add_spanSingleton_mul_eq (a := I * (P : FractionalIdeal A⁰ K))
      (b := 1) (c := I) (mul_le_of_le_one_right' coeIdeal_le_one)
      (mul_ne_zero hI (coeIdeal_ne_zero.mpr hP)) one_ne_zero
    rw [mul_one] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, add_zero] at hx
      refine hlt q (le_trans ?_ (hle q hq))
      rw [hx]
    have hxI : spanSingleton A⁰ x ≤ I := by
      conv_rhs => rw [← hx]
      exact le_add_self
    refine ⟨Units.mk0 x hx0, spanSingleton_le_iff_mem.mp hxI, fun p hp => ?_⟩
    refine le_antisymm ?_ (dede_count_le p (spanSingleton_le_iff_mem.mp hxI))
    by_contra! hc
    rw [dede_count_span, Units.val_mk0] at hc
    obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.mp (show I⁻¹ * spanSingleton A⁰ x ≤ 1 by
      rw [← inv_mul_cancel₀ hI]
      exact mul_le_mul_right hxI _)
    have hx1 : spanSingleton A⁰ x = I * J := by
      rw [hJ, mul_inv_cancel_left₀ hI]
    have hJ0 : J ≠ 0 := by
      rintro rfl
      rw [Ideal.zero_eq_bot, coeIdeal_bot, mul_zero, spanSingleton_eq_zero_iff] at hx1
      exact hx0 hx1
    rw [hx1, count_mul K p hI (coeIdeal_ne_zero.mpr hJ0), count_coeIdeal K p hJ0] at hc
    have h2 : (Associates.mk p.asIdeal).count (Associates.mk J).factors ≠ 0 := by omega
    have h3 : J ≤ p.asIdeal := Ideal.le_of_dvd
      ((Associates.count_ne_zero_iff_dvd hJ0 p.irreducible).mp h2)
    refine hlt p ?_
    conv_lhs => rw [← hx]
    rw [← sup_eq_add]
    refine sup_le (hle p hp) ?_
    rw [hx1]
    exact mul_le_mul_right ((coeIdeal_le_coeIdeal K).mpr h3) I

 
theorem dede_count_isLeast (p : HeightOneSpectrum A) {I : DedeFractional A K} (hI : I ≠ 0) :
    IsLeast (dedeIdealValues p I) (count K p I) := by
  obtain ⟨α, h1, h2⟩ := dede_exists_count {p} hI
  refine ⟨⟨α, h1, h2 p (Finset.mem_singleton_self p)⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact dede_count_le p hβ

 

@[book "thm:dede-factorization"]
theorem dede_factorization :
    (∀ I : Ideal A, I ≠ ⊥ →
      ∃! s : Multiset (Ideal A), (∀ p ∈ s, p.IsPrime ∧ p ≠ ⊥) ∧ s.prod = I) ∧
      ∀ I : DedeFractional A K, I ≠ 0 →
        (∃! n : HeightOneSpectrum A →₀ ℤ,
          I = n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k) ∧
        ∀ n : HeightOneSpectrum A →₀ ℤ,
          I = (n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k) →
          ∀ p, IsLeast (dedeIdealValues p I) (n p) := by
  classical
  refine ⟨fun I hI => ?_, fun I hI => ⟨?_, ?_⟩⟩
  · refine ⟨UniqueFactorizationMonoid.normalizedFactors I, ⟨fun p hp => ?_,
      Ideal.prod_normalizedFactors_eq_self hI⟩, ?_⟩
    · have h := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
      exact ⟨Ideal.isPrime_of_prime h, h.ne_zero⟩
    · rintro s ⟨hs, rfl⟩
      exact (UniqueFactorizationMonoid.normalizedFactors_prod_of_prime fun p hp =>
        (Ideal.prime_iff_isPrime (hs p hp).2).mpr (hs p hp).1).symm
  · let n : HeightOneSpectrum A →₀ ℤ := Finsupp.ofSupportFinite (fun p => count K p I)
      (finite_factors I)
    refine ⟨n, ?_, fun m hm => ?_⟩
    · change I = n.prod fun p k => (p.asIdeal : FractionalIdeal A⁰ K) ^ k
      conv_lhs => rw [← finprod_heightOneSpectrum_factorization' K hI]
      rw [Finsupp.prod]
      refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hp ?_
      have h' : count K p I = 0 := h
      simp only [h', zpow_zero]
    · ext p
      change m p = count K p I
      rw [hm, count_finsuppProd]
  · rintro n hn p
    have h := dede_count_isLeast p hI
    have h1 : count K p I = n p := by
      rw [hn, count_finsuppProd]
    rwa [h1] at h

 

@[book "prop:dede-crt"]
theorem dede_crt {r : ℕ} (p : Fin r → HeightOneSpectrum A) (hp : Function.Injective p) :
    (∀ (a : Fin r → A) (n : Fin r → ℕ), ∃ b : A, ∀ i, b - a i ∈ (p i).asIdeal ^ n i) ∧
      ∀ I : DedeFractional A K, I ≠ 0 → ∃ α : Kˣ, (α : K) ∈ I ∧
        ∀ i, IsLeast (dedeIdealValues (p i) I) (dedeVal (dedeAdic (p i) K) α) := by
  classical
  refine ⟨fun a n => ?_, fun I hI => ?_⟩
  · obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
      (fun i => (p i).asIdeal) n (fun i _ => (p i).prime)
      (fun i _ j _ hij h => hij (hp (HeightOneSpectrum.ext h))) fun i => a i
    exact ⟨b, fun i => hb i (Finset.mem_univ i)⟩
  · obtain ⟨α, h1, h2⟩ := dede_exists_count (Finset.univ.image p) hI
    refine ⟨α, h1, fun i => ?_⟩
    rw [h2 (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]
    exact dede_count_isLeast (p i) hI

 

@[book "prop:dede-two-generators"]
theorem dede_two_generators (I : DedeFractional A K) (α : K) (hα : α ∈ I) (h0 : α ≠ 0) :
    ∃ β ∈ I, I = spanSingleton A⁰ α + spanSingleton A⁰ β := by
  obtain ⟨β, hβ⟩ := exists_add_spanSingleton_mul_eq (spanSingleton_le_iff_mem.mpr hα)
    (spanSingleton_ne_zero_iff.mpr h0) one_ne_zero
  rw [mul_one] at hβ
  refine ⟨β, spanSingleton_le_iff_mem.mp ?_, hβ.symm⟩
  conv_rhs => rw [← hβ]
  exact le_add_self

end Dedekind

 

 

@[book "def:dede-class-group"]
abbrev DedeClassGroup (A : Type u) [CommRing A] [IsDomain A] : Type u := ClassGroup A

 
noncomputable def dedeClass {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] (I : DedeFractional A K) (hI : I ≠ 0) : DedeClassGroup A :=
  ClassGroup.mk K (Units.mk0 I hI)

 

theorem dede_class_eq_iff {A : Type u} [CommRing A] [IsDedekindDomain A] {K : Type v} [Field K]
    [Algebra A K] [IsFractionRing A K] :
    (∀ C : DedeClassGroup A, ∃ (I : DedeFractional A K) (hI : I ≠ 0), dedeClass I hI = C) ∧
      (∀ (I J : DedeFractional A K) (hI : I ≠ 0) (hJ : J ≠ 0),
        dedeClass (I * J) (mul_ne_zero hI hJ) = dedeClass I hI * dedeClass J hJ) ∧
      ∀ (I J : DedeFractional A K) (hI : I ≠ 0) (hJ : J ≠ 0),
        dedeClass I hI = dedeClass J hJ ↔ ∃ α : K, α ≠ 0 ∧ J = spanSingleton A⁰ α * I := by
  refine ⟨fun C => ?_, fun I J hI hJ => ?_, fun I J hI hJ => ?_⟩
  · refine ClassGroup.induction K (fun I => ⟨I, I.ne_zero, ?_⟩) C
    rw [dedeClass, Units.mk0_val]
  · rw [dedeClass, dedeClass, dedeClass, ← map_mul]
    congr 1
    ext1
    rfl
  · rw [dedeClass, dedeClass, eq_comm, ← div_eq_one, ← map_div, ClassGroup.mk_eq_one_iff,
      Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
    constructor
    · rintro ⟨x, hx⟩
      have h1 : J / I = spanSingleton A⁰ x := coeToSubmodule_injective
        (hx.trans (coeToSubmodule_spanSingleton A⁰ x).symm)
      rw [div_eq_iff hI] at h1
      refine ⟨x, ?_, h1⟩
      rintro rfl
      rw [map_zero, zero_mul] at h1
      exact hJ h1
    · rintro ⟨α, h0, h1⟩
      rw [← div_eq_iff hI] at h1
      rw [h1, coeToSubmodule_spanSingleton]
      exact ⟨⟨α, rfl⟩⟩

 

@[book "prop:dede-class-trivial"]
theorem dede_class_trivial (A : Type u) [CommRing A] [IsDedekindDomain A] :
    List.TFAE [Subsingleton (DedeClassGroup A), IsPrincipalIdealRing A,
      UniqueFactorizationMonoid A] := by
  tfae_have 1 → 2 := fun h => by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · rw [hI]
      exact bot_isPrincipal
    · exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI)).mp
        (Subsingleton.elim _ _)
  tfae_have 2 → 1 := fun _ =>
    Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := A)).le
  tfae_have 2 → 3 := fun _ => inferInstance
  tfae_have 3 → 2 := fun _ =>
    IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid A
  tfae_finish

end Fractional

 

section Norms

open Zsqrtd

 

noncomputable def dedeNorm {A : Type u} [CommRing A] (I : Ideal A) : ℕ := Nat.card (A ⧸ I)

 
theorem dede_zsqrtd_domain {d : ℤ} (hd : ¬IsSquare d) : IsDomain (ℤ√d) := by
  have h (a : ℤ√d) : a.norm = 0 ↔ a = 0 :=
    norm_eq_zero (fun n hn => hd ⟨n, hn⟩) a
  have _ : NoZeroDivisors (ℤ√d) := ⟨fun {a b} hab => by
    rw [← h a, ← h b, ← mul_eq_zero, ← norm_mul, hab, norm_zero]⟩
  exact NoZeroDivisors.to_isDomain _

 
noncomputable def dedeZsqrtdBasis (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  Module.Basis.ofEquivFun
    { toFun := fun z => ![z.re, z.im]
      invFun := fun f => ⟨f 0, f 1⟩
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by
        ext i
        have h : c • x = (c : ℤ√d) * x := zsmul_eq_mul x c
        fin_cases i <;> simp [h]
      left_inv := fun x => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }

private theorem dede_card_span {d : ℤ} (hd : ¬IsSquare d) (α : ℤ√d) (hα : α ≠ 0) :
    dedeNorm (Ideal.span {α}) = α.norm.natAbs := by
  have _ := dede_zsqrtd_domain hd
  have _ : Module.Free ℤ (ℤ√d) := Module.Free.of_basis (dedeZsqrtdBasis d)
  have _ : Module.Finite ℤ (ℤ√d) := Module.Finite.of_basis (dedeZsqrtdBasis d)
  have h := Submodule.natAbs_det_basis_change (dedeZsqrtdBasis d)
    ((Ideal.span {α}).restrictScalars ℤ) (Ideal.basisSpanSingleton (dedeZsqrtdBasis d) hα)
  refine h.symm.trans (congrArg Int.natAbs ?_)
  have h0 : dedeZsqrtdBasis d 0 = 1 := by
    rw [dedeZsqrtdBasis, Module.Basis.coe_ofEquivFun]
    rfl
  have h1 : dedeZsqrtdBasis d 1 = sqrtd := by
    rw [dedeZsqrtdBasis, Module.Basis.coe_ofEquivFun]
    rfl
  have hr : ∀ (z : ℤ√d), (dedeZsqrtdBasis d).repr z 0 = z.re := fun z => rfl
  have hi : ∀ (z : ℤ√d), (dedeZsqrtdBasis d).repr z 1 = z.im := fun z => rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Function.comp_apply, hr, hi]
  have e0 := Ideal.basisSpanSingleton_apply (dedeZsqrtdBasis d) hα 0
  have e1 := Ideal.basisSpanSingleton_apply (dedeZsqrtdBasis d) hα 1
  rw [h0] at e0
  rw [h1] at e1
  refine (congrArg₂ (fun x y : ℤ√d => x.re * y.im - y.re * x.im) e0 e1).trans ?_
  simp only [mul_one, re_mul, im_mul, re_sqrtd, im_sqrtd, mul_zero, zero_add, add_zero, norm_def]

 

@[book "lem:dede-norm"]
theorem dede_norm :
    (∀ (A : Type u) [CommRing A] [IsDedekindDomain A],
      (∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → Finite (A ⧸ p)) →
        (∀ I : Ideal A, I ≠ ⊥ → Finite (A ⧸ I)) ∧
          ∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → dedeNorm (I * J) = dedeNorm I * dedeNorm J) ∧
      ∀ d : ℤ, ¬IsSquare d → ∀ α : ℤ√d, α ≠ 0 →
        dedeNorm (Ideal.span {α}) = α.norm.natAbs := by
  refine ⟨fun A _ _ hA => ?_, fun d hd α hα => dede_card_span hd α hα⟩
  rcases finite_or_infinite A with hfin | hinf
  · refine ⟨fun I _ => Quotient.finite _, fun I J hI hJ => ?_⟩
    let _ := (Finite.isField_of_domain A).toField
    rw [(eq_bot_or_eq_top I).resolve_left hI, (eq_bot_or_eq_top J).resolve_left hJ,
      Ideal.top_mul]
    have h : dedeNorm (⊤ : Ideal A) = 1 := Nat.card_unique
    rw [h]
  · have hmul : ∀ I J : Ideal A, dedeNorm (I * J) = dedeNorm I * dedeNorm J :=
      fun I J => cardQuot_mul I J
    refine ⟨fun I hI => ?_, fun I J _ _ => hmul I J⟩
    suffices h : dedeNorm I ≠ 0 from Nat.finite_of_card_ne_zero h
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ I h =>
      rw [Ideal.isUnit_iff.mp h]
      have h : dedeNorm (⊤ : Ideal A) = 1 := Nat.card_unique
      rw [h]
      exact one_ne_zero
    | h₃ I p hI0 hp ih =>
      rw [hmul]
      have _ := hA p (Ideal.isPrime_of_prime hp) hp.ne_zero
      exact mul_ne_zero Nat.card_pos.ne' (ih hI0)

 

 
noncomputable def dedeQuadHom {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    ℤ√d →+* ZMod p :=
  Zsqrtd.lift ⟨(r : ZMod p), by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 - d) p).mpr hr
    push_cast at h
    rw [← sub_eq_zero, ← h]
    ring⟩

private theorem dede_quadHom_apply {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) (z : ℤ√d) :
    dedeQuadHom hr z = ((z.re + z.im * r : ℤ) : ZMod p) := by
  rw [dedeQuadHom, Zsqrtd.lift_apply_apply]
  push_cast
  rfl

 
theorem dede_quad_ker {d : ℤ} {p : ℕ} {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} = RingHom.ker (dedeQuadHom hr) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun z hz => ?_
  · rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, dede_quadHom_apply]
      simp
  · rw [RingHom.mem_ker, dede_quadHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨c, hc⟩ := hz
    refine Ideal.mem_span_pair.mpr ⟨(c : ℤ√d), (z.im : ℤ√d), ?_⟩
    ext
    · simp only [re_add, re_mul, re_intCast, re_natCast, im_intCast, im_natCast, re_sub, re_sqrtd,
        im_sub, im_sqrtd]
      linear_combination -hc
    · simp

private theorem dede_quad_prime {d : ℤ} {p : ℕ} (hp : p.Prime) {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - d) :
    (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}).IsPrime ∧
      dedeNorm (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [dede_quad_ker hr]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  have hs : Function.Surjective (dedeQuadHom hr) := fun x => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n, map_intCast _ n⟩
  rw [dedeNorm, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

 

@[book "prop:dede-quadratic-primes"]
theorem dede_quadratic_primes (d : ℤ) (hd : Squarefree d) (h4 : d % 4 = 2 ∨ d % 4 = 3) (p : ℕ)
    (hp : p.Prime) :
    (∀ r : ℤ, r ^ 2 ≡ d [ZMOD p] →
      ((Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}).IsPrime ∧
          dedeNorm (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)}) = p) ∧
        ((Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)}).IsPrime ∧
          dedeNorm (Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)}) = p) ∧
        Ideal.span {(p : ℤ√d)} = Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} *
          Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)} ∧
        (Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} = Ideal.span {(p : ℤ√d), sqrtd + (r : ℤ√d)} ↔
          (p : ℤ) ∣ 2 * r)) ∧
      ((¬∃ r : ℤ, r ^ 2 ≡ d [ZMOD p]) →
        (Ideal.span {(p : ℤ√d)}).IsPrime ∧ dedeNorm (Ideal.span {(p : ℤ√d)}) = p ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro r hr0
    have hr : (p : ℤ) ∣ r ^ 2 - d := hr0.symm.dvd
    have hr' : (p : ℤ) ∣ (-r) ^ 2 - d := by rwa [neg_sq]
    have hs : sqrtd + (r : ℤ√d) = sqrtd - ((-r : ℤ) : ℤ√d) := by
      rw [Int.cast_neg, sub_neg_eq_add]
    refine ⟨dede_quad_prime hp hr, ?_, ?_, ?_⟩
    · rw [hs]
      exact dede_quad_prime hp hr'
    · have hbez : ∃ x y z : ℤ, (p : ℤ) = x * p ^ 2 + y * (2 * r * p) + z * (d - r ^ 2) := by
        by_cases h2 : (p : ℤ) ^ 2 ∣ d - r ^ 2
        · have h3 : ¬(p : ℤ) ∣ 2 * r := by
            intro h3
            rcases (Nat.Prime.eq_two_or_odd' hp) with rfl | hodd
            · obtain ⟨c, hc⟩ := h2
              obtain ⟨m, hm⟩ := Int.even_or_odd' r
              rcases hm with rfl | rfl <;> ring_nf at hc <;> omega
            · rcases hpZ.dvd_or_dvd h3 with h5 | h5
              · have h6 : p ∣ 2 := by exact_mod_cast h5
                have h7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h6
                rw [h7] at hodd
                exact absurd hodd (by decide)
              · have h6 : (p : ℤ) * p ∣ d := by
                  have h7 : (p : ℤ) ^ 2 ∣ r ^ 2 := pow_dvd_pow_of_dvd h5 2
                  have h8 := dvd_add h2 h7
                  rwa [sub_add_cancel, sq] at h8
                exact hpZ.not_isUnit (hd _ h6)
          obtain ⟨a, b, hab⟩ := (Int.prime_iff_natAbs_prime.mpr
            (by simpa using hp)).coprime_iff_not_dvd.mpr h3
          exact ⟨a, b, 0, by linear_combination -(p : ℤ) * hab⟩
        · obtain ⟨c, hc⟩ := hr
          have h3 : ¬(p : ℤ) ∣ c := by
            rintro ⟨e, rfl⟩
            exact h2 ⟨-e, by linear_combination -hc⟩
          obtain ⟨a, b, hab⟩ := (Int.prime_iff_natAbs_prime.mpr
            (by simpa using hp)).coprime_iff_not_dvd.mpr h3
          exact ⟨a, 0, -b, by linear_combination -(p : ℤ) * hab - b * hc⟩
      rw [Ideal.span_pair_mul_span_pair]
      have hd2 : (sqrtd : ℤ√d) * sqrtd = (d : ℤ√d) := dmuld
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rw [Set.singleton_subset_iff, SetLike.mem_coe]
        obtain ⟨x, y, z, h⟩ := hbez
        have h' : (p : ℤ√d) = (x : ℤ√d) * ((p : ℤ√d) * (p : ℤ√d)) +
              (y : ℤ√d) * ((p : ℤ√d) * (sqrtd + (r : ℤ√d))) -
            (y : ℤ√d) * ((sqrtd - (r : ℤ√d)) * (p : ℤ√d)) +
              (z : ℤ√d) * ((sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))) := by
          have h1 := congrArg (Int.cast : ℤ → ℤ√d) h
          push_cast at h1
          linear_combination h1 - (z : ℤ√d) * hd2
        have hm : ∀ w ∈ ({(p : ℤ√d) * p, (p : ℤ√d) * (sqrtd + (r : ℤ√d)),
            (sqrtd - (r : ℤ√d)) * (p : ℤ√d), (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))} :
              Set (ℤ√d)), ∀ c : ℤ√d,
            c * w ∈ Ideal.span ({(p : ℤ√d) * p, (p : ℤ√d) * (sqrtd + (r : ℤ√d)),
              (sqrtd - (r : ℤ√d)) * (p : ℤ√d), (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))} :
                Set (ℤ√d)) := fun w hw c =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span hw)
        have key := Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _
          (hm ((p : ℤ√d) * p) (by simp) (x : ℤ√d))
          (hm ((p : ℤ√d) * (sqrtd + (r : ℤ√d))) (by simp) (y : ℤ√d)))
          (hm ((sqrtd - (r : ℤ√d)) * (p : ℤ√d)) (by simp) (y : ℤ√d)))
          (hm ((sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d))) (by simp) (z : ℤ√d))
        rwa [← h'] at key
      · obtain ⟨c, hc⟩ := hr
        have hc' : (sqrtd - (r : ℤ√d)) * (sqrtd + (r : ℤ√d)) = (p : ℤ√d) * ((-c : ℤ) : ℤ√d) := by
          have h1 := congrArg (Int.cast : ℤ → ℤ√d) hc
          push_cast at h1 ⊢
          linear_combination hd2 - h1
        rintro x (rfl | rfl | rfl | rfl)
        · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
        · exact Ideal.mem_span_singleton.mpr ⟨_, hc'⟩
    · constructor
      · intro h
        have h1 : sqrtd + (r : ℤ√d) ∈ Ideal.span {(p : ℤ√d), sqrtd - (r : ℤ√d)} := by
          rw [h]
          exact Ideal.subset_span (by simp)
        rw [dede_quad_ker hr, RingHom.mem_ker, dede_quadHom_apply,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
        convert h1 using 1
        simp
        ring
      · rintro ⟨c, hc⟩
        have hc' : (2 : ℤ√d) * r = p * c := by exact_mod_cast congrArg (Int.cast : ℤ → ℤ√d) hc
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro x (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.mem_span_pair.mpr ⟨-c, 1, by linear_combination hc'⟩
        · rintro x (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.mem_span_pair.mpr ⟨c, 1, by linear_combination -hc'⟩
  · intro hno
    have hsq : ¬IsSquare d := by
      rintro ⟨k, rfl⟩
      exact hno ⟨k, by rw [sq]⟩
    have _ := dede_zsqrtd_domain hsq
    have hp0 : (p : ℤ√d) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    refine ⟨?_, ?_⟩
    · rw [Ideal.span_singleton_prime hp0]
      have key : ∀ z : ℤ√d, (p : ℤ) ∣ z.norm → (p : ℤ√d) ∣ z := by
        intro z hz
        rw [norm_def] at hz
        have hb : (p : ℤ) ∣ z.im := by
          by_contra hb
          have hF : Fact p.Prime := ⟨hp⟩
          have hb' : ((z.im : ℤ) : ZMod p) ≠ 0 := fun h =>
            hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
          obtain ⟨r, hr⟩ := ZMod.intCast_surjective ((z.re : ZMod p) / (z.im : ZMod p))
          refine hno ⟨r, ?_⟩
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [hr, div_pow, div_eq_iff (pow_ne_zero 2 hb')]
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
          push_cast at h1
          linear_combination h1
        have ha : (p : ℤ) ∣ z.re := by
          have h1 : (p : ℤ) ∣ z.re * z.re := by
            have h2 := dvd_add hz (hb.mul_left (d * z.im))
            rwa [sub_add_cancel] at h2
          exact (hpZ.dvd_or_dvd h1).elim id id
        have h1 := (intCast_dvd (p : ℤ) z).mpr ⟨ha, hb⟩
        rwa [Int.cast_natCast] at h1
      refine ⟨hp0, ?_, fun x y hxy => ?_⟩
      · intro hu
        have h1 := (isUnit_iff_norm_isUnit _).mp hu
        rw [Zsqrtd.norm_natCast] at h1
        exact hpZ.not_isUnit (isUnit_of_mul_isUnit_left h1)
      · obtain ⟨c, hc⟩ := hxy
        have h1 : (p : ℤ) ∣ x.norm * y.norm := by
          rw [← Zsqrtd.norm_mul, hc, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, mul_assoc]
          exact dvd_mul_right _ _
        exact (hpZ.dvd_or_dvd h1).imp (key x) (key y)
    · rw [dede_card_span hsq _ hp0, Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast, sq]

end Norms

 

 

@[book "lem:dede-short-vector"]
theorem dede_short_vector (α₁ α₂ : ℂ) (Δ : ℝ) (hΔ : Δ = |(starRingEnd ℂ α₁ * α₂).im|)
    (hpos : 0 < Δ) (α : ℂ) (hα : α ∈ Submodule.span ℤ {α₁, α₂}) (h0 : α ≠ 0)
    (hmin : ∀ γ ∈ Submodule.span ℤ {α₁, α₂}, γ ≠ 0 → ‖α‖ ≤ ‖γ‖) :
    ‖α‖ ^ 2 ≤ 2 / √3 * Δ := by
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hα
  set α : ℂ := m • α₁ + n • α₂ with hαd
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr h0
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    have hg0 : Int.gcd m n ≠ 0 := by
      intro hg0
      rw [Int.gcd_eq_zero_iff] at hg0
      exact h0 (by rw [hαd, hg0.1, hg0.2]; simp)
    obtain ⟨m', hm'⟩ := Int.gcd_dvd_left m n
    obtain ⟨n', hn'⟩ := Int.gcd_dvd_right m n
    have h1 : α = (Int.gcd m n : ℂ) * (m' • α₁ + n' • α₂) := by
      have h2 : (m : ℂ) = (Int.gcd m n : ℂ) * m' := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm'
      have h3 : (n : ℂ) = (Int.gcd m n : ℂ) * n' := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hn'
      rw [hαd]
      simp only [zsmul_eq_mul]
      linear_combination α₁ * h2 + α₂ * h3
    have h2 : m' • α₁ + n' • α₂ ≠ 0 := by
      intro h2
      rw [h2, mul_zero] at h1
      exact h0 h1
    have h3 := hmin _ (Submodule.mem_span_pair.mpr ⟨m', n', rfl⟩) h2
    have h4 : (2 : ℝ) ≤ (Int.gcd m n : ℝ) := by
      have : 2 ≤ Int.gcd m n := by omega
      exact_mod_cast this
    have h5 : ‖α‖ = (Int.gcd m n : ℝ) * ‖m' • α₁ + n' • α₂‖ := by
      conv_lhs => rw [h1]
      rw [norm_mul, Complex.norm_natCast]
    have h6 := norm_pos_iff.mpr h2
    nlinarith
  obtain ⟨x, y, hxy⟩ := hcop
  let β : ℂ := (-y) • α₁ + x • α₂
  let q : ℤ := round ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2)
  let γ : ℂ := β - q • α
  have hγ : γ ∈ Submodule.span ℤ {α₁, α₂} :=
    Submodule.mem_span_pair.mpr ⟨-y - q * m, x - q * n, by
      simp only [γ, β, hαd, zsmul_eq_mul]
      push_cast
      ring⟩
  have hαα : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (starRingEnd ℂ α * γ).im = (starRingEnd ℂ α₁ * α₂).im := by
    have h1 : (starRingEnd ℂ α * γ).im = (starRingEnd ℂ α * β).im := by
      have h2 : starRingEnd ℂ α * γ = starRingEnd ℂ α * β - (q : ℂ) * (‖α‖ ^ 2 : ℝ) := by
        rw [← hαα]
        simp only [γ, zsmul_eq_mul]
        ring
      rw [h2, Complex.sub_im, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im,
        sub_zero]
    rw [h1]
    have h3 : (x : ℝ) * m + y * n = 1 := by exact_mod_cast hxy
    simp only [β, hαd, zsmul_eq_mul, map_add, map_mul, map_intCast, Complex.mul_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    linear_combination (α₁.re * α₂.im - α₁.im * α₂.re) * h3
  have hre : |(starRingEnd ℂ α * γ).re| ≤ ‖α‖ ^ 2 / 2 := by
    have h2 : starRingEnd ℂ α * γ = starRingEnd ℂ α * β - (q : ℂ) * (‖α‖ ^ 2 : ℝ) := by
      rw [← hαα]
      simp only [γ, zsmul_eq_mul]
      ring
    have h3 : (starRingEnd ℂ α * γ).re =
        ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2 - q) * ‖α‖ ^ 2 := by
      rw [h2, Complex.sub_re, sub_mul, div_mul_cancel₀ _ (pow_pos hαpos 2).ne']
      congr 1
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h3, abs_mul, abs_of_pos (pow_pos hαpos 2)]
    have h4 := abs_sub_round ((starRingEnd ℂ α * β).re / ‖α‖ ^ 2)
    have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos hαpos 2).le
    calc _ ≤ 1 / 2 * ‖α‖ ^ 2 := h5
      _ = _ := by ring
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, mul_zero, Complex.zero_im] at him
    rw [hΔ, ← him, abs_zero] at hpos
    exact lt_irrefl _ hpos
  have h1 := hmin γ hγ hγ0
  have h2 : (‖α‖ * ‖γ‖) ^ 2 = (starRingEnd ℂ α * γ).re ^ 2 + Δ ^ 2 := by
    rw [hΔ, sq_abs, ← him]
    have h3 : ‖α‖ * ‖γ‖ = ‖starRingEnd ℂ α * γ‖ := by rw [norm_mul, Complex.norm_conj]
    rw [h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h3 : (starRingEnd ℂ α * γ).re ^ 2 ≤ (‖α‖ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h4 : (‖α‖ ^ 2) ^ 2 ≤ (‖α‖ * ‖γ‖) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) 2
  have h5 : (0 : ℝ) < √3 := by positivity
  have h6 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, h6]
  nlinarith

 

section ZSqrtFive

open Zsqrtd nonZeroDivisors

private theorem dede_five_approx (u v : ℚ) : ∃ a b : ℤ,
    (u - a) ^ 2 + 5 * (v - b) ^ 2 < 1 ∨ (2 * u - a) ^ 2 + 5 * (2 * v - b) ^ 2 < 1 := by
  have hsq : ∀ x : ℚ, (x - round x) ^ 2 ≤ 1 / 4 := fun x => by
    have h := abs_sub_round x
    rw [← sq_abs]
    nlinarith [abs_nonneg (x - round x)]
  have hv := abs_le.mp (abs_sub_round v)
  by_cases h : 5 * (v - round v) ^ 2 < 3 / 4
  · exact ⟨round u, round v, Or.inl (by linarith [hsq u])⟩
  · push Not at h
    have hu := hsq (2 * u)
    rcases le_total 0 (v - round v) with h0 | h0
    · refine ⟨round (2 * u), 2 * round v + 1, Or.inr ?_⟩
      push_cast
      have h1 : 19 / 50 ≤ v - round v := by
        by_contra! hc
        nlinarith
      nlinarith
    · refine ⟨round (2 * u), 2 * round v - 1, Or.inr ?_⟩
      push_cast
      have h1 : v - round v ≤ -(19 / 50) := by
        by_contra! hc
        nlinarith
      nlinarith

private theorem dede_five_not_square : ¬IsSquare (-5 : ℤ) := by
  rintro ⟨k, hk⟩
  nlinarith [mul_self_nonneg k]

 
instance dede_five_domain : IsDomain (ℤ√(-5)) := dede_zsqrtd_domain dede_five_not_square

 
def dedeFiveP : Ideal (ℤ√(-5)) := Ideal.span {2, 1 + sqrtd}

private theorem dede_mem_fiveP (z : ℤ√(-5)) : z ∈ dedeFiveP ↔ 2 ∣ z.re + z.im := by
  rw [dedeFiveP, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp only [re_add, re_mul, im_add, im_mul, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
      im_sqrtd]
    refine ⟨a.re + a.im + b.re - 2 * b.im, ?_⟩
    push_cast
    ring
  · rintro ⟨c, hc⟩
    refine ⟨((c - z.im : ℤ) : ℤ√(-5)), (z.im : ℤ√(-5)), ?_⟩
    ext
    · simp only [re_add, re_mul, im_add, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
        im_sqrtd, re_intCast, im_intCast]
      push_cast
      linarith
    · simp only [re_add, im_mul, im_add, re_ofNat, im_ofNat, re_one, im_one, re_sqrtd,
        im_sqrtd, re_intCast, im_intCast]
      push_cast
      ring

private theorem dede_five_mul : dedeFiveP * dedeFiveP = Ideal.span {2} := by
  rw [dedeFiveP, Ideal.span_pair_mul_span_pair]
  have hs : (sqrtd : ℤ√(-5)) * sqrtd = -5 := by
    rw [dmuld]
    norm_num
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
    · exact Ideal.mem_span_singleton.mpr ⟨-2 + sqrtd, by linear_combination hs⟩
  · rw [Set.singleton_subset_iff, SetLike.mem_coe]
    have h : (2 : ℤ√(-5)) = (2 * 2) * 2 + (1 + sqrtd) * (1 + sqrtd) - 2 * (1 + sqrtd) := by
      linear_combination -hs
    have hm : ∀ w ∈ ({2 * 2, 2 * (1 + sqrtd), (1 + sqrtd) * 2, (1 + sqrtd) * (1 + sqrtd)} :
        Set (ℤ√(-5))), w ∈ Ideal.span ({2 * 2, 2 * (1 + sqrtd), (1 + sqrtd) * 2,
          (1 + sqrtd) * (1 + sqrtd)} : Set (ℤ√(-5))) := fun w hw => Ideal.subset_span hw
    have key := Ideal.sub_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right 2 _ (hm (2 * 2) (by simp)))
      (hm ((1 + sqrtd) * (1 + sqrtd)) (by simp))) (hm (2 * (1 + sqrtd)) (by simp))
    rwa [← h] at key

private theorem dede_five_contains_two (J : Ideal (ℤ√(-5))) (hJ : 2 ∈ J) :
    J = ⊤ ∨ J = dedeFiveP ∨ J = Ideal.span {2} := by
  have h2 : ∀ z : ℤ√(-5), 2 * z ∈ J := fun z => Ideal.mul_mem_right _ _ hJ
  by_cases h1 : ∃ x ∈ J, ¬2 ∣ x.re + x.im
  · refine Or.inl ((Ideal.eq_top_iff_one J).mpr ?_)
    obtain ⟨x, hx, hodd⟩ := h1
    obtain ⟨a, ha⟩ := Int.even_or_odd' x.re
    obtain ⟨b, hb⟩ := Int.even_or_odd' x.im
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · omega
    · have h3 : (sqrtd : ℤ√(-5)) ∈ J := by
        have h4 := J.sub_mem hx (h2 ⟨a, b⟩)
        convert h4 using 1
        ext <;> simp [ha, hb]
      have h4 := J.add_mem (J.mul_mem_left sqrtd h3) (h2 3)
      convert h4 using 1
      ext <;> simp
    · have h4 := J.sub_mem hx (h2 ⟨a, b⟩)
      convert h4 using 1
      ext <;> simp [ha, hb]
    · omega
  · push Not at h1
    have hle : J ≤ dedeFiveP := fun x hx => (dede_mem_fiveP x).mpr (h1 x hx)
    by_cases h3 : ∃ x ∈ J, ¬2 ∣ x.re
    · refine Or.inr (Or.inl (le_antisymm hle (Ideal.span_le.mpr ?_)))
      obtain ⟨x, hx, hodd⟩ := h3
      have h4 := h1 x hx
      obtain ⟨a, ha⟩ : ∃ a, x.re = 2 * a + 1 := ⟨x.re / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, x.im = 2 * b + 1 := ⟨x.im / 2, by omega⟩
      rintro y (rfl | rfl)
      · exact hJ
      · have h5 := J.sub_mem hx (h2 ⟨a, b⟩)
        rw [SetLike.mem_coe]
        convert h5 using 1
        ext <;> simp [ha, hb]
    · push Not at h3
      refine Or.inr (Or.inr (le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr ?_)))
      · have h4 := h1 x hx
        have h5 := h3 x hx
        rw [Ideal.mem_span_singleton]
        have h6 := (Zsqrtd.intCast_dvd 2 x).mpr ⟨h5, by omega⟩
        exact_mod_cast h6
      · rwa [Set.singleton_subset_iff]

 
private theorem dede_five_reduce (I : Ideal (ℤ√(-5))) (hI : I ≠ ⊥) :
    ∃ (α : ℤ√(-5)) (J : Ideal (ℤ√(-5))), α ≠ 0 ∧ Ideal.span {2} * I = Ideal.span {α} * J ∧
      (J = ⊤ ∨ J = dedeFiveP ∨ J = Ideal.span {2}) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨α, ⟨hα, hα0⟩, hmin⟩ := (measure fun z : ℤ√(-5) => z.norm.natAbs).wf.has_min
    {z | z ∈ I ∧ z ≠ 0} ⟨x, hx, hx0⟩
  have hnn : ∀ z : ℤ√(-5), 0 ≤ z.norm := norm_nonneg (by norm_num)
  have hpos : 0 < α.norm := lt_of_le_of_ne (hnn α) fun h =>
    hα0 ((norm_eq_zero_iff (by norm_num) α).mp h.symm)
  have hstep : ∀ β ∈ I, ∀ q : ℤ√(-5),
      ((β * star α).re - q.re * α.norm) ^ 2 + 5 * ((β * star α).im - q.im * α.norm) ^ 2 <
        α.norm ^ 2 → β = q * α := by
    intro β hβ q h
    by_contra hne
    refine hmin (β - q * α) ⟨I.sub_mem hβ (I.mul_mem_left q hα), sub_ne_zero.mpr hne⟩ ?_
    change (β - q * α).norm.natAbs < α.norm.natAbs
    have h1 : (β - q * α).norm * α.norm = ((β * star α).re - q.re * α.norm) ^ 2 +
        5 * ((β * star α).im - q.im * α.norm) ^ 2 := by
      simp only [norm_def, re_sub, im_sub, re_mul, im_mul, re_star, im_star]
      ring
    have h2 : (β - q * α).norm < α.norm := by
      rw [← h1, sq] at h
      exact lt_of_mul_lt_mul_right h hpos.le
    have h3 := hnn (β - q * α)
    omega
  have hdvd : ∀ β ∈ I, α ∣ 2 * β := by
    intro β hβ
    have hN : (0 : ℚ) < α.norm := by exact_mod_cast hpos
    obtain ⟨a, b, h⟩ := dede_five_approx ((β * star α).re / α.norm) ((β * star α).im / α.norm)
    rcases h with h | h
    · have h1 : β = ⟨a, b⟩ * α := by
        refine hstep β hβ ⟨a, b⟩ ?_
        have h2 := mul_lt_mul_of_pos_right h (pow_pos hN 2)
        have h3 : (((β * star α).re - a * α.norm : ℚ)) ^ 2 +
            5 * ((β * star α).im - b * α.norm) ^ 2 < (α.norm : ℚ) ^ 2 := by
          calc _ = ((((β * star α).re : ℚ) / α.norm - a) ^ 2 +
                5 * (((β * star α).im : ℚ) / α.norm - b) ^ 2) * (α.norm : ℚ) ^ 2 := by
                field_simp
            _ < _ := by linarith
        exact_mod_cast h3
      exact ⟨2 * ⟨a, b⟩, by rw [h1]; ring⟩
    · have h1 : 2 * β = ⟨a, b⟩ * α := by
        refine hstep (2 * β) (I.mul_mem_left 2 hβ) ⟨a, b⟩ ?_
        have h2 := mul_lt_mul_of_pos_right h (pow_pos hN 2)
        have hr : (2 * β * star α).re = 2 * (β * star α).re := by
          rw [mul_assoc]
          simp
        have hi : (2 * β * star α).im = 2 * (β * star α).im := by
          rw [mul_assoc]
          simp
        rw [hr, hi]
        have h3 : ((2 * (β * star α).re - a * α.norm : ℚ)) ^ 2 +
            5 * (2 * (β * star α).im - b * α.norm) ^ 2 < (α.norm : ℚ) ^ 2 := by
          calc _ = ((2 * (((β * star α).re : ℚ) / α.norm) - a) ^ 2 +
                5 * (2 * (((β * star α).im : ℚ) / α.norm) - b) ^ 2) * (α.norm : ℚ) ^ 2 := by
                field_simp
            _ < _ := by linarith
        exact_mod_cast h3
      exact ⟨⟨a, b⟩, by rw [h1, mul_comm]⟩
  let J : Ideal (ℤ√(-5)) := Submodule.comap (LinearMap.mulLeft (ℤ√(-5)) α) (Ideal.span {2} * I)
  have hJ : ∀ z, z ∈ J ↔ α * z ∈ Ideal.span {2} * I := fun z => Iff.rfl
  refine ⟨α, J, hα0, ?_, dede_five_contains_two J ?_⟩
  · ext z
    rw [Ideal.mem_span_singleton_mul (I := J)]
    constructor
    · intro hz
      obtain ⟨β, hβ, rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
      obtain ⟨y, hy⟩ := hdvd β hβ
      exact ⟨y, (hJ y).mpr (by rwa [← hy]), hy.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hJ y).mp hy
  · rw [hJ, mul_comm α 2]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) hα

 
instance dede_five_dedekind : IsDedekindDomain (ℤ√(-5)) := by
  refine (dede_invertible (ℤ√(-5)) (FractionRing (ℤ√(-5)))).mpr fun X hX => ?_
  have hu : ∀ c : ℤ√(-5), c ≠ 0 → IsUnit ((Ideal.span {c} : Ideal (ℤ√(-5))) :
      FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
    intro c hc
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact (IsUnit.mk0 _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc)).map _
  have h2 : (2 : ℤ√(-5)) ≠ 0 := two_ne_zero
  have hI : ∀ I : Ideal (ℤ√(-5)), I ≠ ⊥ →
      IsUnit (I : FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
    intro I hI
    obtain ⟨α, J, hα, h, hJ⟩ := dede_five_reduce I hI
    have hJu : IsUnit (J : FractionalIdeal (ℤ√(-5))⁰ (FractionRing (ℤ√(-5)))) := by
      rcases hJ with rfl | rfl | rfl
      · rw [FractionalIdeal.coeIdeal_top]
        exact isUnit_one
      · have h1 := hu 2 h2
        rw [← dede_five_mul, FractionalIdeal.coeIdeal_mul] at h1
        exact isUnit_of_mul_isUnit_left h1
      · exact hu 2 h2
    have h1 := (hu α hα).mul hJu
    rw [← FractionalIdeal.coeIdeal_mul, ← h, FractionalIdeal.coeIdeal_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  obtain ⟨a, I, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul X
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, mul_zero] at h
    exact hX h
  refine isUnit_iff_exists_inv.mp ?_
  rw [h]
  exact ((IsUnit.mk0 _ (inv_ne_zero (IsFractionRing.to_map_eq_zero_iff.not.mpr ha))).map _).mul
    (hI I hI0)

private theorem dede_five_not_principal : ¬dedeFiveP.IsPrincipal := by
  rintro ⟨x, hx⟩
  have hx' : dedeFiveP = Ideal.span {x} := hx
  have h1 : x ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← hx', dede_mem_fiveP]
    simp
  have h2 : x ∣ 1 + sqrtd := by
    rw [← Ideal.mem_span_singleton, ← hx', dede_mem_fiveP]
    simp
  have n1 : x.norm ∣ 4 := by
    obtain ⟨y, hy⟩ := h1
    refine ⟨y.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hy]
    simp [norm_def]
  have n2 : x.norm ∣ 6 := by
    obtain ⟨y, hy⟩ := h2
    refine ⟨y.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hy]
    simp [norm_def]
  have n3 : x.norm ∣ 2 := by
    have h := dvd_sub n2 n1
    norm_num at h
    exact h
  have hnn : 0 ≤ x.norm := norm_nonneg (by norm_num) x
  have hle := Int.le_of_dvd (by norm_num) n3
  have hne : x.norm ≠ 0 := by
    intro h0
    rw [h0] at n3
    norm_num at n3
  have hcases : x.norm = 1 ∨ x.norm = 2 := by omega
  rcases hcases with h | h
  · have hu := (norm_eq_one_iff' (by norm_num) x).mp h
    have ht : dedeFiveP = ⊤ := by rw [hx', Ideal.span_singleton_eq_top.mpr hu]
    have h3 := (dede_mem_fiveP 1).mp (ht ▸ Submodule.mem_top)
    norm_num at h3
  · rw [norm_def] at h
    have h5 := mul_self_nonneg x.re
    have h6 : x.im < 1 := by nlinarith
    have h7 : -1 < x.im := by nlinarith
    have him : x.im = 0 := by omega
    rw [him] at h
    have h3 : x.re < 2 := by nlinarith
    have h4 : -2 < x.re := by nlinarith
    interval_cases x.re <;> omega

 

@[book "prop:dede-class-z-sqrt-5"]
theorem dede_class_z_sqrt_5 : Nat.card (DedeClassGroup (ℤ√(-5))) = 2 ∧
    ∃ hP : Ideal.span {2, 1 + sqrtd} ∈ (Ideal (ℤ√(-5)))⁰,
      Subgroup.zpowers (ClassGroup.mk0 ⟨Ideal.span {2, 1 + sqrtd}, hP⟩) = ⊤ := by
  have h20 : (2 : ℤ√(-5)) ≠ 0 := two_ne_zero
  have hP0 : dedeFiveP ≠ ⊥ := by
    intro h
    have h1 : (2 : ℤ√(-5)) ∈ dedeFiveP := Ideal.subset_span (by simp)
    rw [h] at h1
    exact h20 h1
  have hP : dedeFiveP ∈ (Ideal (ℤ√(-5)))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hP0
  have hc1 : ClassGroup.mk0 ⟨dedeFiveP, hP⟩ ≠ 1 := fun h =>
    dede_five_not_principal ((ClassGroup.mk0_eq_one_iff hP).mp h)
  have hall : ∀ C : ClassGroup (ℤ√(-5)), C = 1 ∨ C = ClassGroup.mk0 ⟨dedeFiveP, hP⟩ := by
    intro C
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective C
    obtain ⟨α, J, hα, h, hJ⟩ := dede_five_reduce I (mem_nonZeroDivisors_iff_ne_zero.mp hI)
    have hJ0 : J ∈ (Ideal (ℤ√(-5)))⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      rintro rfl
      rw [mul_zero, mul_eq_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h
      exact h.elim h20 (mem_nonZeroDivisors_iff_ne_zero.mp hI)
    have h1 : ClassGroup.mk0 ⟨I, hI⟩ = ClassGroup.mk0 ⟨J, hJ0⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mpr ⟨2, α, h20, hα, h⟩
    rw [h1]
    rcases hJ with rfl | rfl | rfl
    · exact Or.inl ((ClassGroup.mk0_eq_one_iff hJ0).mpr inferInstance)
    · exact Or.inr rfl
    · exact Or.inl ((ClassGroup.mk0_eq_one_iff hJ0).mpr ⟨⟨2, rfl⟩⟩)
  refine ⟨Nat.card_eq_two_iff.mpr ⟨1, _, hc1.symm, ?_⟩, hP, ?_⟩
  · exact Set.eq_univ_of_forall fun C => hall C
  · rw [eq_top_iff]
    intro C _
    rcases hall C with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

end ZSqrtFive

 

section Modules

open nonZeroDivisors TensorProduct

private theorem dede_split {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N] (φ : M →ₗ[R] N)
    (hφ : Function.Surjective φ) : Nonempty ((LinearMap.ker φ × N) ≃ₗ[R] M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ
  have hs' : ∀ x, φ (s x) = x := fun x => LinearMap.congr_fun hs x
  refine ⟨LinearEquiv.ofBijective ((LinearMap.ker φ).subtype.coprod s) ⟨?_, fun m => ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨a, ha⟩, b⟩ h
    have h1 : a + s b = 0 := h
    have h2 := congrArg φ h1
    rw [map_add, hs', LinearMap.mem_ker.mp ha, zero_add, map_zero] at h2
    subst h2
    rw [map_zero, add_zero] at h1
    subst h1
    exact Submodule.zero_mem _
  · refine ⟨(⟨m - s (φ m), ?_⟩, φ m), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hs', sub_self]
    · change m - s (φ m) + s (φ m) = m
      exact sub_add_cancel _ _

private theorem dede_projective (R : Type u) (M : Type v) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  have _ : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

private theorem dede_finrank_ideal {R : Type u} [CommRing R] [IsDedekindDomain R] (I : Ideal R)
    (hI : I ≠ ⊥) : Module.finrank R I = 1 := by
  have h1 : Module.finrank R I ≤ Module.finrank R R :=
    LinearMap.finrank_le_finrank_of_injective (f := I.subtype) I.injective_subtype
  rw [Module.finrank_self] at h1
  have _ : Nontrivial I := (Submodule.nontrivial_iff_ne_bot).mpr hI
  have h2 : 0 < Module.finrank R I := Module.finrank_pos
  omega

private theorem dede_sum_of_ideals {R : Type u} [CommRing R] [IsDedekindDomain R] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M],
      Module.finrank R M = n → ∃ I : Fin n → Ideal R, (∀ i, I i ≠ ⊥) ∧
        Nonempty (M ≃ₗ[R] ((i : Fin n) → I i)) := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have _ : Subsingleton M := (Module.finrank_zero_iff (R := R)).mp h
    exact ⟨fun _ => ⊤, fun i => i.elim0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ n ih =>
    intro M _ _ _ _ h
    have _ : Module.Projective R M := dede_projective R M
    have _ : Nontrivial M := (Module.finrank_pos_iff (R := R)).mp (by omega)
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual R M, φ m ≠ 0 := by
      by_contra! hc
      exact hm ((Module.forall_dual_apply_eq_zero_iff R m).mp hc)
    let J : Ideal R := LinearMap.range φ
    have hJ : J ≠ ⊥ := fun hb => hφ (by
      have h1 : φ m ∈ J := ⟨m, rfl⟩
      rwa [hb] at h1)
    have _ : Module.Projective R J := dede_projective R J
    obtain ⟨e⟩ := dede_split (N := J) φ.rangeRestrict φ.surjective_rangeRestrict
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ.rangeRestrict)
    have hq1 : Module.finrank R (M ⧸ LinearMap.ker φ.rangeRestrict) = 1 := by
      rw [(φ.rangeRestrict.quotKerEquivOfSurjective φ.surjective_rangeRestrict).finrank_eq]
      exact dede_finrank_ideal J hJ
    obtain ⟨I, hI, ⟨f⟩⟩ := ih (LinearMap.ker φ.rangeRestrict) (by omega)
    refine ⟨Fin.cons J I, fun i => ?_, ⟨?_⟩⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hJ
      · exact hI i
    · exact e.symm.trans ((LinearEquiv.prodComm R _ _).trans
        (((LinearEquiv.refl R J).prodCongr f).trans
          (Fin.consLinearEquiv R (fun i => ((Fin.cons J I : Fin (n + 1) → Ideal R) i)))))

 

@[book "prop:dede-torsion-free"]
theorem dede_torsion_free (R : Type u) [CommRing R] [DedeDedekind R] (K : Type w)
    [Field K] [Algebra R K] [IsFractionRing R K] (M : Type v) [AddCommGroup M] [Module R M] :
    ((Module.Finite R M ∧ Module.IsTorsionFree R M) →
      (∃ I : Fin (Module.finrank K (K ⊗[R] M)) → Ideal R, (∀ i, I i ≠ ⊥) ∧
        Nonempty (M ≃ₗ[R] ((i : Fin (Module.finrank K (K ⊗[R] M))) → I i))) ∧
      Module.Projective R M) ∧
    (Module.Projective R M → Module.IsTorsionFree R M) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, dede_projective R M⟩, fun h => ?_⟩
  · refine dede_sum_of_ideals _ M ?_
    have _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
      (IsFractionRing.injective R K)
    exact (TensorProduct.isBaseChange R M K).finrank_eq.symm
  · infer_instance

private theorem dede_ker_equiv {R : Type u} [CommRing R] (I J : Ideal R) (hIJ : I * J = I ⊓ J) :
    Nonempty ((I * J : Ideal R) ≃ₗ[R] LinearMap.ker (I.subtype.coprod J.subtype)) := by
  have h1 : I * J ≤ I := hIJ ▸ inf_le_left
  have h2 : I * J ≤ J := hIJ ▸ inf_le_right
  let g : (I * J : Ideal R) →ₗ[R] (I × J) :=
    (Submodule.inclusion h1).prod (-Submodule.inclusion h2)
  have hg : Function.Injective g := fun a b hab =>
    Subtype.ext (congrArg (fun z : I × J => (z.1 : R)) hab)
  have hr : LinearMap.range g = LinearMap.ker (I.subtype.coprod J.subtype) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact add_neg_cancel (c : R)
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      have h3 : a + b = 0 := hab
      have h4 : b = -a := (neg_eq_of_add_eq_zero_right h3).symm
      subst h4
      have h5 : a ∈ I * J := by
        rw [hIJ]
        exact ⟨ha, neg_neg a ▸ J.neg_mem hb⟩
      exact ⟨⟨a, h5⟩, rfl⟩
  exact ⟨(LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hr)⟩

private theorem dede_coprime_sum {R : Type u} [CommRing R] (I J : Ideal R) (h : IsCoprime I J) :
    Nonempty ((I × J) ≃ₗ[R] (R × (I * J : Ideal R))) := by
  have hs : Function.Surjective (I.subtype.coprod J.subtype) := by
    intro r
    have h1 : r ∈ I ⊔ J := by
      rw [Ideal.isCoprime_iff_sup_eq.mp h]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h1
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  obtain ⟨e⟩ := dede_split _ hs
  obtain ⟨g⟩ := dede_ker_equiv I J (Ideal.mul_eq_inf_of_isCoprime h)
  exact ⟨e.symm.trans ((LinearEquiv.prodComm R _ _).trans
    ((LinearEquiv.refl R R).prodCongr g.symm))⟩

section Fractional

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
  [IsFractionRing R K]

private theorem dede_scale (I J : FractionalIdeal R⁰ K) (c : K) (hc : c ≠ 0)
    (h : I = FractionalIdeal.spanSingleton R⁰ c * J) :
    Nonempty ((J : Submodule R K) ≃ₗ[R] (I : Submodule R K)) := by
  have hm : ∀ x ∈ J, c * x ∈ I := fun x hx => by
    rw [h]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨x, hx, rfl⟩
  let g : (J : Submodule R K) →ₗ[R] (I : Submodule R K) :=
    ((LinearMap.mulLeft R c).restrict (p := (J : Submodule R K)) (q := (I : Submodule R K)) hm)
  refine ⟨LinearEquiv.ofBijective g ⟨fun a b hab => ?_, ?_⟩⟩
  · exact Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    have hy' : y ∈ I := hy
    rw [h] at hy'
    obtain ⟨x, hx, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy'
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem dede_coe_equiv (I : Ideal R) :
    Nonempty (I ≃ₗ[R] ((I : FractionalIdeal R⁰ K) : Submodule R K)) := by
  let g : I →ₗ[R] ((I : FractionalIdeal R⁰ K) : Submodule R K) :=
    ((Algebra.linearMap R K).restrict (p := I)
      (q := ((I : FractionalIdeal R⁰ K) : Submodule R K))
      fun x hx => (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨x, hx, rfl⟩)
  refine ⟨LinearEquiv.ofBijective g ⟨fun a b hab => ?_, ?_⟩⟩
  · exact Subtype.ext (IsFractionRing.injective R K (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem dede_exists_ideal [IsDomain R] (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ (c : K) (I₀ : Ideal R), c ≠ 0 ∧ I₀ ≠ ⊥ ∧
      I = FractionalIdeal.spanSingleton R⁰ c * (I₀ : FractionalIdeal R⁰ K) := by
  obtain ⟨a, I₀, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  refine ⟨_, I₀, inv_ne_zero (IsFractionRing.to_map_eq_zero_iff.not.mpr ha), ?_, h⟩
  rintro rfl
  rw [FractionalIdeal.coeIdeal_bot, mul_zero] at h
  exact hI h

end Fractional

 

@[book "prop:dede-sum"]
theorem dede_sum (R : Type u) [CommRing R] [DedeDedekind R] (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (I J : DedeFractional R K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((↥(I : Submodule R K) × ↥(J : Submodule R K)) ≃ₗ[R]
      (R × ↥((I * J : DedeFractional R K) : Submodule R K))) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  obtain ⟨a, I₀, ha, hI₀, rfl⟩ := dede_exists_ideal I hI
  obtain ⟨b, J₀, hb, hJ₀, rfl⟩ := dede_exists_ideal J hJ
  have hI₀' : I₀ ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI₀
  obtain ⟨⟨I₁, hI₁⟩, hc, hcop⟩ :=
    ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 ⟨I₀, hI₀'⟩) hJ₀
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  change Ideal.span {x} * I₁ = Ideal.span {y} * I₀ at hxy
  have hx' : algebraMap R K x ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hx
  have hy' : algebraMap R K y ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hy
  have h1 : (I₀ : FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰
      ((algebraMap R K y)⁻¹ * algebraMap R K x) * (I₁ : FractionalIdeal R⁰ K) := by
    have h2 := congrArg (fun L : Ideal R => (L : FractionalIdeal R⁰ K)) hxy
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at h2
    rw [map_mul, mul_assoc, h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy', map_one, one_mul]
  have hd : (algebraMap R K y)⁻¹ * algebraMap R K x ≠ 0 := mul_ne_zero (inv_ne_zero hy') hx'
  obtain ⟨e⟩ := dede_coprime_sum I₁ J₀ hcop
  obtain ⟨e₁⟩ := dede_coe_equiv (K := K) I₁
  obtain ⟨e₂⟩ := dede_coe_equiv (K := K) J₀
  obtain ⟨e₃⟩ := dede_coe_equiv (K := K) (I₁ * J₀)
  obtain ⟨f₁⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ a * (I₀ : FractionalIdeal R⁰ K))
    (I₁ : FractionalIdeal R⁰ K) (a * ((algebraMap R K y)⁻¹ * algebraMap R K x))
    (mul_ne_zero ha hd) (by rw [h1, ← mul_assoc, ← map_mul])
  obtain ⟨f₂⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ b * (J₀ : FractionalIdeal R⁰ K))
    (J₀ : FractionalIdeal R⁰ K) b hb rfl
  obtain ⟨f₃⟩ := dede_scale (FractionalIdeal.spanSingleton R⁰ a * (I₀ : FractionalIdeal R⁰ K) *
      (FractionalIdeal.spanSingleton R⁰ b * (J₀ : FractionalIdeal R⁰ K)))
    ((I₁ * J₀ : Ideal R) : FractionalIdeal R⁰ K)
    (a * ((algebraMap R K y)⁻¹ * algebraMap R K x) * b) (mul_ne_zero (mul_ne_zero ha hd) hb) (by
      rw [h1, FractionalIdeal.coeIdeal_mul, map_mul _ _ b, map_mul _ a]
      ring)
  exact ⟨((e₁.trans f₁).prodCongr (e₂.trans f₂)).symm.trans
    (e.trans ((LinearEquiv.refl R R).prodCongr (e₃.trans f₃)))⟩

private theorem dede_sum_ideal {R : Type u} [CommRing R] [IsDedekindDomain R] (I J : Ideal R)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : Nonempty ((I × J) ≃ₗ[R] (R × (I * J : Ideal R))) := by
  obtain ⟨e⟩ := dede_sum R (FractionRing R) (I : FractionalIdeal R⁰ (FractionRing R))
    (J : FractionalIdeal R⁰ (FractionRing R)) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
    (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
  obtain ⟨e₁⟩ := dede_coe_equiv (K := FractionRing R) I
  obtain ⟨e₂⟩ := dede_coe_equiv (K := FractionRing R) J
  obtain ⟨e₃⟩ := dede_coe_equiv (K := FractionRing R) (I * J)
  rw [FractionalIdeal.coeIdeal_mul] at e₃
  exact ⟨(e₁.prodCongr e₂).trans (e.trans ((LinearEquiv.refl R R).prodCongr e₃.symm))⟩

private theorem dede_rearrange {R A F J Q : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] [AddCommGroup J] [Module R J] [AddCommGroup Q] [Module R Q]
    (e : (A × J) ≃ₗ[R] (R × Q)) : Nonempty ((A × (F × J)) ≃ₗ[R] ((R × F) × Q)) := by
  have e₁ := (LinearEquiv.prodAssoc R A F J).symm
  have e₂ := (LinearEquiv.prodComm R A F).prodCongr (LinearEquiv.refl R J)
  have e₃ := LinearEquiv.prodAssoc R F A J
  have e₄ := (LinearEquiv.refl R F).prodCongr e
  have e₅ := (LinearEquiv.prodAssoc R F R Q).symm
  have e₆ := (LinearEquiv.prodComm R F R).prodCongr (LinearEquiv.refl R Q)
  exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))⟩

private theorem dede_collect {R : Type u} [CommRing R] [IsDedekindDomain R] (n : ℕ) :
    ∀ I : Fin (n + 1) → Ideal R, (∀ i, I i ≠ ⊥) → ∃ J : Ideal R, J ≠ ⊥ ∧
      Nonempty (((i : Fin (n + 1)) → I i) ≃ₗ[R] ((Fin n → R) × J)) := by
  induction n with
  | zero =>
    intro I hI
    have e₁ : (I 0 × ((i : Fin 0) → I i.succ)) ≃ₗ[R] ((i : Fin 1) → I i) :=
      Fin.consLinearEquiv R (fun i : Fin 1 => I i)
    have e₂ := LinearEquiv.prodComm R (I 0) ((i : Fin 0) → I i.succ)
    have e₃ : ((i : Fin 0) → I i.succ) ≃ₗ[R] (Fin 0 → R) := LinearEquiv.ofSubsingleton _ _
    exact ⟨I 0, hI 0, ⟨e₁.symm.trans (e₂.trans (e₃.prodCongr (LinearEquiv.refl R (I 0))))⟩⟩
  | succ n ih =>
    intro I hI
    obtain ⟨J, hJ, ⟨e⟩⟩ := ih (fun i => I i.succ) fun i => hI i.succ
    obtain ⟨f⟩ := dede_sum_ideal (I 0) J (hI 0) hJ
    obtain ⟨g⟩ := dede_rearrange (F := Fin n → R) f
    have e₁ : (I 0 × ((i : Fin (n + 1)) → I i.succ)) ≃ₗ[R] ((i : Fin (n + 2)) → I i) :=
      Fin.consLinearEquiv R (fun i : Fin (n + 2) => I i)
    have e₂ : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
      Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R)
    exact ⟨I 0 * J, mul_ne_zero (hI 0) hJ,
      ⟨e₁.symm.trans (((LinearEquiv.refl R (I 0)).prodCongr e).trans
        (g.trans (e₂.prodCongr (LinearEquiv.refl R _))))⟩⟩

end Modules

section Steinitz

open nonZeroDivisors

 
def dedeCoord {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R) (i : Fin a ⊕ Unit) :
    ((Fin a → R) × J) →ₗ[R] R :=
  Sum.elim (fun k => LinearMap.proj k ∘ₗ LinearMap.fst R _ _)
    (fun _ => J.subtype ∘ₗ LinearMap.snd R _ _) i

 
def dedeMat {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (m : Fin a ⊕ Unit → (Fin a → R) × J) : Matrix (Fin a ⊕ Unit) (Fin a ⊕ Unit) R :=
  Matrix.of fun i j => dedeCoord J i (m j)

private theorem dede_det_mem {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (m : Fin a ⊕ Unit → (Fin a → R) × J) : (dedeMat J m).det ∈ J := by
  rw [Matrix.det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (J.mem_of_dvd (Finset.dvd_prod_of_mem _
    (Finset.mem_univ (σ.symm (Sum.inr ())))) ?_) _
  rw [Equiv.apply_symm_apply]
  exact (m (σ.symm (Sum.inr ()))).2.2

private theorem dede_det_surj {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R) (c : J) :
    ∃ m : Fin a ⊕ Unit → (Fin a → R) × J, (dedeMat J m).det = c := by
  refine ⟨Sum.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, c)), ?_⟩
  have h : dedeMat J (Sum.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, c))) =
      Matrix.diagonal (Sum.elim (fun _ : Fin a => (1 : R)) (fun _ : Unit => (c : R))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [dedeMat, dedeCoord, Matrix.diagonal_apply, Pi.single_apply]
    · simp [dedeMat, dedeCoord]
    · simp [dedeMat, dedeCoord]
    · simp [dedeMat, dedeCoord]
  rw [h, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp

private theorem dede_linear_formula {R : Type u} [CommRing R] {a : ℕ} (J : Ideal R)
    (ψ : ((Fin a → R) × J) →ₗ[R] R) (c : J) (m : (Fin a → R) × J) :
    (c : R) * ψ m = ∑ k, ((c : R) * ψ (Pi.single k 1, 0)) * m.1 k + ψ (0, c) * m.2 := by
  obtain ⟨x, y⟩ := m
  have h1 : ψ (x, y) = ψ (x, 0) + ψ (0, y) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h2 : ψ (x, 0) = ∑ k, x k * ψ (Pi.single k 1, 0) := by
    have h := LinearMap.pi_apply_eq_sum_univ (ψ ∘ₗ LinearMap.inl R _ _) x
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    have h' : (fun j => if k = j then (1 : R) else 0) = Pi.single k 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [h']
    rfl
  have h3 : (c : R) * ψ (0, y) = ψ (0, c) * y := by
    have h4 : (c : R) • ((0, y) : (Fin a → R) × J) = (y : R) • (0, c) := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact (smul_zero _).trans (smul_zero _).symm
      · exact mul_comm _ _
    have h5 := congrArg ψ h4
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h5
    rw [h5, mul_comm]
  rw [h1, mul_add, h3, h2, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem dede_transport {R : Type u} [CommRing R] {a : ℕ} (J J' : Ideal R)
    (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin a → R) × J')) (c : J) :
    ∃ V : Matrix (Fin a ⊕ Unit) (Fin a ⊕ Unit) R, ∀ m : Fin a ⊕ Unit → (Fin a → R) × J,
      (c : R) ^ (a + 1) * (dedeMat J' fun j => f (m j)).det = V.det * (dedeMat J m).det := by
  refine ⟨Matrix.of fun i j => Sum.elim
    (fun k => (c : R) * dedeCoord J' i (f (Pi.single k 1, 0)))
    (fun _ => dedeCoord J' i (f (0, c))) j, fun m => ?_⟩
  rw [← Matrix.det_mul]
  have h : (c : R) ^ (a + 1) = (c : R) ^ Fintype.card (Fin a ⊕ Unit) := by simp
  rw [h, ← Matrix.det_smul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 := dede_linear_formula J (dedeCoord J' i ∘ₗ f.toLinearMap) c (m j)
  simpa [dedeMat, dedeCoord] using h1

private theorem dede_rank_le {R : Type u} [CommRing R] [IsDomain R] {a b : ℕ} (J J' : Ideal R)
    (hJ : J ≠ ⊥) (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin b → R) × J')) : a ≤ b := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  let g : ((Fin a → R) × R) →ₗ[R] ((Fin a → R) × J) :=
    LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton R J ⟨c, hc⟩)
  have hg : Function.Injective g := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : r * c = s * c := congrArg (fun z => (z.2 : R)) h
    rw [h1, mul_right_cancel₀ hc0 h2]
  let g' : ((Fin b → R) × J') →ₗ[R] ((Fin b → R) × R) :=
    LinearMap.prodMap LinearMap.id J'.subtype
  have hg' : Function.Injective g' := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : (r : R) = s := congrArg Prod.snd h
    rw [h1, Subtype.ext h2]
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := g' ∘ₗ f.toLinearMap ∘ₗ g) (hg'.comp (f.injective.comp hg))
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_self] at h
  omega

private theorem dede_steinitz_class {R : Type u} [CommRing R] [IsDomain R] {K : Type v} [Field K]
    [Algebra R K] [IsFractionRing R K] {a : ℕ} (J J' : Ideal R) (hJ : J ≠ ⊥) (hJ' : J' ≠ ⊥)
    (f : ((Fin a → R) × J) ≃ₗ[R] ((Fin a → R) × J')) : ∃ l : K, l ≠ 0 ∧
      (J' : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ l * (J : FractionalIdeal R⁰ K) := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨V, hV⟩ := dede_transport J J' f ⟨c, hc⟩
  have hcK : algebraMap R K c ^ (a + 1) ≠ 0 :=
    pow_ne_zero _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc0)
  have key : ∀ m : Fin a ⊕ Unit → (Fin a → R) × J,
      algebraMap R K (dedeMat J' fun j => f (m j)).det =
        algebraMap R K V.det / algebraMap R K c ^ (a + 1) *
          algebraMap R K (dedeMat J m).det := by
    intro m
    have h := congrArg (algebraMap R K) (hV m)
    rw [map_mul, map_mul, map_pow] at h
    rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hcK]
  refine ⟨algebraMap R K V.det / algebraMap R K c ^ (a + 1), ?_, le_antisymm ?_ ?_⟩
  · intro h0
    obtain ⟨c', hc', hc0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ'
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J' ⟨c', hc'⟩
    have h := key fun j => f.symm (m j)
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [hm, h0, zero_mul] at h
    exact hc0' (IsFractionRing.to_map_eq_zero_iff.mp h)
  · intro x hx
    obtain ⟨c', hc', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J' ⟨c', hc'⟩
    have h := key fun j => f.symm (m j)
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [hm] at h
    refine FractionalIdeal.mem_singleton_mul.mpr
      ⟨_, FractionalIdeal.mem_coeIdeal_of_mem R⁰ (dede_det_mem J fun j => f.symm (m j)), h⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    obtain ⟨m, hm⟩ := dede_det_surj (a := a) J ⟨d, hd⟩
    have h := key m
    rw [hm] at h
    rw [← h]
    exact FractionalIdeal.mem_coeIdeal_of_mem R⁰ (dede_det_mem J' fun j => f (m j))

 

@[book "thm:dede-steinitz"]
theorem dede_steinitz (R : Type u) [CommRing R] [DedeDedekind R] (K : Type w)
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ J J' : Ideal R, J ≠ ⊥ → J' ≠ ⊥ →
      Nonempty ((J × J') ≃ₗ[R] (R × (J * J' : Ideal R)))) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
      (Module.Projective R M ↔ Module.IsTorsionFree R M) ∧
      (Module.IsTorsionFree R M → ∃ n : ℕ, 1 ≤ n ∧ ∃ J : Ideal R, J ≠ ⊥ ∧
        Nonempty (M ≃ₗ[R] ((Fin (n - 1) → R) × J)))) ∧
    (∀ (n m : ℕ) (J J' : Ideal R), 1 ≤ n → 1 ≤ m → J ≠ ⊥ → J' ≠ ⊥ →
      (Nonempty (((Fin (n - 1) → R) × J) ≃ₗ[R] ((Fin (m - 1) → R) × J')) ↔
        n = m ∧ ∃ l : K, l ≠ 0 ∧ (J' : FractionalIdeal R⁰ K) =
          FractionalIdeal.spanSingleton R⁰ l * (J : FractionalIdeal R⁰ K))) := by
  have _ : IsDedekindDomain R := ‹DedeDedekind R›
  refine ⟨dede_sum_ideal, fun M _ _ _ _ => ⟨⟨fun h => ?_, fun h => dede_projective R M⟩,
    fun h => ?_⟩, fun n m J J' hn hm hJ hJ' => ⟨fun ⟨f⟩ => ?_, ?_⟩⟩
  · infer_instance
  · have hpos : 0 < Module.finrank R M := Module.finrank_pos
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank R M = n + 1 := ⟨Module.finrank R M - 1, by omega⟩
    obtain ⟨I, hI, ⟨e⟩⟩ := dede_sum_of_ideals (n + 1) M hn
    obtain ⟨J, hJ, ⟨f⟩⟩ := dede_collect n I hI
    exact ⟨n + 1, by omega, J, hJ, ⟨e.trans f⟩⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
    have hab : a = b := le_antisymm (dede_rank_le J J' hJ f) (dede_rank_le J' J hJ' f.symm)
    subst hab
    exact ⟨rfl, dede_steinitz_class J J' hJ hJ' f⟩
  · rintro ⟨rfl, l, hl, h⟩
    obtain ⟨e⟩ := dede_scale (J' : FractionalIdeal R⁰ K) (J : FractionalIdeal R⁰ K) l hl h
    obtain ⟨e₁⟩ := dede_coe_equiv (K := K) J
    obtain ⟨e₂⟩ := dede_coe_equiv (K := K) J'
    exact ⟨(LinearEquiv.refl R _).prodCongr (e₁.trans (e.trans e₂.symm))⟩

end Steinitz

end Math3.A7
```
-/

/-!
## A7 Chapter 11: Regular local rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch11RegularLocalRings.lean) · 21 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 11 of A7 Commutative Algebra. The cotangent space of a local ring is
Mathlib's `IsLocalRing.CotangentSpace`, a regular local ring is `IsRegularLocalRing`, and a regular
ring is `IsRegularRing`. The dimension theorem and the multiplicity come from Chapter 9, the
completion from Chapter 8 and the points of affine space from Chapter 6.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Math3.A7.Ch01PrimeSpectrum
import Math3.A7.Ch06Nullstellensatz
import Math3.A7.Ch08Completion
import Math3.A7.Ch09HilbertSamuel

 

namespace Math3.A7

universe u v w

open scoped Pointwise

 

 

@[book "def:rlr-cotangent"]
abbrev RlrCotangent (A : Type u) [CommRing A] [IsLocalRing A] : Type u :=
  IsLocalRing.CotangentSpace A

 
@[book "def:rlr-edim"]
noncomputable def rlrEdim (A : Type u) [CommRing A] [IsLocalRing A] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField A) (RlrCotangent A)

private theorem rlr_span_iff {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {ι : Type v} (x : ι → A) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A) :
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ↔
      Submodule.span (IsLocalRing.ResidueField A) (Set.range fun i =>
        (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) = ⊤ := by
  have h1 : (Set.range fun i => (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) =
      (IsLocalRing.maximalIdeal A).toCotangent ''
        Set.range (fun i => (⟨x i, hx i⟩ : IsLocalRing.maximalIdeal A)) := by
    rw [← Set.range_comp]
    rfl
  have h2 := Submodule.map_injective_of_injective
    (Submodule.injective_subtype (IsLocalRing.maximalIdeal A))
  rw [h1, IsLocalRing.CotangentSpace.span_image_eq_top_iff, ← h2.eq_iff, Submodule.map_span,
    ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem rlr_edim_le {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (x : Fin r → A) (h : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A) :
    rlrEdim A ≤ r := by
  have hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i =>
    h ▸ Ideal.subset_span ⟨i, rfl⟩
  have h1 := (rlr_span_iff x hx).mp h
  have h2 := finrank_range_le_card (R := IsLocalRing.ResidueField A) (fun i =>
    (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩)
  rw [Set.finrank, h1, finrank_top, Fintype.card_fin] at h2
  exact h2

private theorem rlr_exists_gen (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ x : Fin (rlrEdim A) → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A := by
  let b := Module.finBasis (IsLocalRing.ResidueField A) (RlrCotangent A)
  choose y hy using fun i => (IsLocalRing.maximalIdeal A).toCotangent_surjective (b i)
  refine ⟨fun i => (y i : A), (rlr_span_iff _ fun i => (y i).2).mpr ?_⟩
  simp only [Subtype.coe_eta, hy]
  exact b.span_eq

private theorem rlr_dim_le (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim A ≤ rlrEdim A := by
  have h := ringKrullDim_le_spanFinrank_maximalIdeal A
  rwa [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h

 

@[book "prop:rlr-dim-edim"]
theorem rlr_dim_edim (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (∀ (r : ℕ) (x : Fin r → A) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ↔
        Submodule.span (IsLocalRing.ResidueField A) (Set.range fun i =>
          (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) = ⊤) ∧
    Module.Finite (IsLocalRing.ResidueField A) (RlrCotangent A) ∧
    IsLeast {r : ℕ | ∃ x : Fin r → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A}
      (rlrEdim A) ∧
    ringKrullDim A ≤ rlrEdim A :=
  ⟨fun _ x hx => rlr_span_iff x hx, inferInstance,
    ⟨rlr_exists_gen A, fun _ ⟨x, hx⟩ => rlr_edim_le x hx⟩, rlr_dim_le A⟩

 

def rlrImage {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A) :
    Submodule (IsLocalRing.ResidueField A) (RlrCotangent A) where
  carrier := {v | ∃ x : IsLocalRing.maximalIdeal A, (x : A) ∈ I ∧
    (IsLocalRing.maximalIdeal A).toCotangent x = v}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨a • x, I.mul_mem_left a hx, ?_⟩
    rw [map_smul]
    exact (algebraMap_smul (IsLocalRing.ResidueField A) a _).symm

private theorem rlr_comap_max {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] (hs : Function.Surjective (algebraMap A B)) :
    (IsLocalRing.maximalIdeal B).comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs)

private theorem rlr_length_cot (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.length A (RlrCotangent A) = rlrEdim A := by
  rw [Module.length_eq_of_surjective (R := IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective, Module.length_eq_finrank]
  rfl

private theorem rlr_edim_surj
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] (hs : Function.Surjective (algebraMap A B)) :
    rlrEdim B + Module.finrank (IsLocalRing.ResidueField A)
      (rlrImage (RingHom.ker (algebraMap A B))) = rlrEdim A := by
  have hN : IsNoetherianRing B := isNoetherianRing_of_surjective A B _ hs
  have hk : RingHom.ker (algebraMap A B) ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have eq : (IsLocalRing.maximalIdeal B).comap (algebraMap A B) =
      RingHom.ker (algebraMap A B) ⊔ IsLocalRing.maximalIdeal A := by
    rw [rlr_comap_max hs, sup_eq_right.mpr hk]
  have h1 := Ideal.mapCotangent_surjective_of_comap_eq hs eq
  have h2 := Ideal.mapCotangent_ker_of_surjective hs eq
  have h3 : (rlrImage (RingHom.ker (algebraMap A B))).restrictScalars A =
      LinearMap.ker (Ideal.mapCotangent (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
        (Algebra.ofId A B) (le_of_le_of_eq le_sup_right eq.symm)) := by
    rw [h2]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩
  have h4 := Module.length_eq_add_of_exact _ _ (Submodule.injective_subtype _) h1
    (LinearMap.exact_subtype_ker_map _)
  have h5 : Module.length A (IsLocalRing.maximalIdeal B).Cotangent = rlrEdim B := by
    rw [Module.length_eq_of_surjective (R := B) hs]
    exact rlr_length_cot B
  have h6 : Module.length A ((rlrImage (RingHom.ker (algebraMap A B))).restrictScalars A) =
      Module.finrank (IsLocalRing.ResidueField A)
        (rlrImage (RingHom.ker (algebraMap A B))) := by
    rw [← Module.length_eq_finrank]
    exact Module.length_eq_of_surjective (S := A) (R := IsLocalRing.ResidueField A)
      (M := rlrImage (RingHom.ker (algebraMap A B))) IsLocalRing.residue_surjective
  rw [h5, ← h3, h6] at h4
  have h7 := (rlr_length_cot A).symm.trans h4
  norm_cast at h7
  omega

private theorem rlr_image_span_singleton {A : Type u} [CommRing A] [IsLocalRing A]
    (x : IsLocalRing.maximalIdeal A) :
    rlrImage (Ideal.span {(x : A)}) =
      Submodule.span (IsLocalRing.ResidueField A)
        {(IsLocalRing.maximalIdeal A).toCotangent x} := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : y = a • x := Subtype.ext ha.symm
    rw [h1, map_smul, ← algebraMap_smul (IsLocalRing.ResidueField A) a]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨x, Ideal.mem_span_singleton_self _, rfl⟩

private theorem rlr_local_quot {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
    (hI : I ≤ IsLocalRing.maximalIdeal A) : IsLocalRing (A ⧸ I) := by
  have h1 : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private theorem rlr_edim_quot {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    rlrEdim (A ⧸ I) + Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A := by
  have h := rlr_edim_surj (A := A) (B := A ⧸ I) Ideal.Quotient.mk_surjective
  rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at h

private theorem rlr_edim_quot_not {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) (hx2 : x ∉ IsLocalRing.maximalIdeal A ^ 2)
    [IsLocalRing (A ⧸ Ideal.span {x})] : rlrEdim (A ⧸ Ideal.span {x}) + 1 = rlrEdim A := by
  have h := rlr_edim_quot (Ideal.span {x})
  have h1 := rlr_image_span_singleton (⟨x, hx⟩ : IsLocalRing.maximalIdeal A)
  rw [h1, finrank_span_singleton] at h
  · exact h
  · rwa [Ne, Ideal.toCotangent_eq_zero]

 

@[book "lem:rlr-cut"]
theorem rlr_cut {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (∀ I : Ideal A, I ≤ IsLocalRing.maximalIdeal A → ∃ _ : IsLocalRing (A ⧸ I),
      rlrEdim (A ⧸ I) + Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A) ∧
    (∀ x ∈ IsLocalRing.maximalIdeal A, ∃ _ : IsLocalRing (A ⧸ Ideal.span {x}),
      (x ∉ IsLocalRing.maximalIdeal A ^ 2 → rlrEdim (A ⧸ Ideal.span {x}) + 1 = rlrEdim A) ∧
      (x ∈ IsLocalRing.maximalIdeal A ^ 2 → rlrEdim (A ⧸ Ideal.span {x}) = rlrEdim A)) := by
  refine ⟨fun I hI => ⟨rlr_local_quot hI, ?_⟩, fun x hx =>
    ⟨rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx), ?_, ?_⟩⟩
  · have := rlr_local_quot hI
    exact rlr_edim_quot I
  · have := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    exact fun hx2 => rlr_edim_quot_not hx hx2
  · have := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    intro hx2
    have h := rlr_edim_quot (Ideal.span {x})
    have h1 := rlr_image_span_singleton (⟨x, hx⟩ : IsLocalRing.maximalIdeal A)
    rw [h1, (Ideal.toCotangent_eq_zero _ _).mpr hx2, Submodule.span_zero_singleton,
      finrank_bot] at h
    exact h

 

 

@[book "def:rlr-regular-local"]
abbrev RlrRegularLocal (A : Type u) [CommRing A] : Prop := IsRegularLocalRing A

private theorem rlr_regular_iff (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    RlrRegularLocal A ↔ ringKrullDim A = rlrEdim A :=
  (IsRegularLocalRing.iff_finrank_cotangentSpace A).trans eq_comm

private theorem rlr_dim_eq (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ringKrullDim A = rlrEdim A :=
  (rlr_regular_iff A).mp inferInstance

private theorem rlr_regular_of_le {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : (rlrEdim A : WithBot ℕ∞) ≤ ringKrullDim A) : IsRegularLocalRing A :=
  (rlr_regular_iff A).mpr (le_antisymm (rlr_dim_le A) h)

 

 

@[book "lem:rlr-avoid"]
theorem rlr_avoid {A : Type u} [CommRing A] [IsLocalRing A]
    (hm : IsLocalRing.maximalIdeal A ≠ IsLocalRing.maximalIdeal A ^ 2) {ι : Type v} [Finite ι]
    (p : ι → Ideal A) (hp : ∀ i, (p i).IsPrime) (hne : ∀ i, p i ≠ IsLocalRing.maximalIdeal A) :
    ∃ x ∈ IsLocalRing.maximalIdeal A, x ∉ IsLocalRing.maximalIdeal A ^ 2 ∧ ∀ i, x ∉ p i := by
  have := Fintype.ofFinite ι
  let f : Option ι → Ideal A := fun o => o.elim (IsLocalRing.maximalIdeal A ^ 2) p
  by_contra! hcon
  have h1 : (IsLocalRing.maximalIdeal A : Set A) ⊆
      ⋃ i ∈ ((Finset.univ : Finset (Option ι)) : Set (Option ι)), (f i : Set A) := by
    intro x hx
    by_cases hx2 : x ∈ IsLocalRing.maximalIdeal A ^ 2
    · exact Set.mem_iUnion₂.mpr ⟨none, Finset.mem_coe.mpr (Finset.mem_univ _), hx2⟩
    · obtain ⟨i, hi⟩ := hcon x hx hx2
      exact Set.mem_iUnion₂.mpr ⟨some i, Finset.mem_coe.mpr (Finset.mem_univ _), hi⟩
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime none none fun i _ hi _ => by
    cases i with
    | none => exact absurd rfl hi
    | some i => exact hp i).mp h1
  cases i with
  | none => exact hm (le_antisymm hi (Ideal.pow_le_self two_ne_zero))
  | some i => exact hne i ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le (hp i).ne_top hi).symm

private theorem rlr_quot_regular {A : Type u} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hx : x ∈ IsLocalRing.maximalIdeal A) (hx2 : x ∉ IsLocalRing.maximalIdeal A ^ 2) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) ∧
      ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A := by
  have h0 := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have h1 := rlr_edim_quot_not hx hx2
  have h2 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
  have h3 : x • (⊤ : Ideal A) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [h3, rlr_dim_eq A, ← h1] at h2
  have h4 := rlr_dim_le (A ⧸ Ideal.span {x})
  have h5 : (rlrEdim (A ⧸ Ideal.span {x}) : WithBot ℕ∞) ≤
      ringKrullDim (A ⧸ Ideal.span {x}) := by
    rw [Nat.cast_add, Nat.cast_one] at h2
    exact ENat.WithBot.add_le_add_one_right_iff.mp h2
  refine ⟨rlr_regular_of_le h5, ?_⟩
  rw [le_antisymm h4 h5, rlr_dim_eq A, ← h1, Nat.cast_add, Nat.cast_one]

private theorem rlr_field_of_edim {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : rlrEdim A = 0) : IsField A :=
  IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp h

private theorem rlr_domain_aux (n : ℕ) : ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    rlrEdim A = n → IsDomain A := by
  induction n with
  | zero => exact fun A _ _ h => (rlr_field_of_edim h).isDomain
  | succ n ih =>
    intro A _ _ hn
    have hm : IsLocalRing.maximalIdeal A ≠ IsLocalRing.maximalIdeal A ^ 2 := by
      intro h
      have h1 : Subsingleton (IsLocalRing.maximalIdeal A).Cotangent :=
        (IsLocalRing.maximalIdeal A).cotangent_subsingleton_iff.mpr
          ((pow_two _).symm.trans h.symm)
      have h2 : rlrEdim A = 0 :=
        IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr
          (IsLocalRing.subsingleton_cotangentSpace_iff.mp h1)
      omega
    have hfin : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
    obtain ⟨x, hx, hx2, hxp⟩ := rlr_avoid hm (fun p : minimalPrimes A => (p : Ideal A))
      (fun p => p.2.1.1) (by
        intro p hp
        have h1 : (IsLocalRing.maximalIdeal A).height = 0 :=
          Ideal.height_eq_zero_iff.mpr (hp ▸ p.2)
        have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
        rw [h1, rlr_dim_eq A, hn] at h2
        have h3 : (0 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h2
        norm_cast at h3)
    obtain ⟨hr, -⟩ := rlr_quot_regular hx hx2
    have h1 := rlr_edim_quot_not hx hx2
    have hd := ih (A ⧸ Ideal.span {x}) (by omega)
    have hxpr : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hd
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
    have hp1 : p.IsPrime := hp.1.1
    have h2 : p ≤ IsLocalRing.maximalIdeal A • p := by
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hpx hy)
      have h3 : a ∈ p := (hp1.mem_or_mem hy).resolve_right (hxp ⟨p, hp⟩)
      rw [mul_comm]
      exact Submodule.smul_mem_smul hx h3
    have h3 := Submodule.eq_bot_of_le_smul_of_le_jacobson _ p (IsNoetherian.noetherian p) h2
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    rw [h3] at hp1
    exact IsDomain.of_bot_isPrime A

 
@[book "thm:rlr-domain"]
theorem rlr_domain (A : Type u) [CommRing A] [IsRegularLocalRing A] : IsDomain A :=
  rlr_domain_aux _ A rfl

 

@[book "prop:rlr-dimension-one"]
theorem rlr_dimension_one (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h1 : ringKrullDim A = 1) :
    RlrRegularLocal A ↔ ∃ _ : IsDomain A, IsDiscreteValuationRing A := by
  constructor
  · intro hr
    have hd := rlr_domain A
    refine ⟨hd, ?_⟩
    have h2 : rlrEdim A = 1 := by
      have h3 := (rlr_dim_eq A).symm.trans h1
      exact_mod_cast h3
    have hnf : ¬ IsField A := by
      intro hf
      have := IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr hf
      change rlrEdim A = 0 at this
      omega
    have h3 := ((IsDiscreteValuationRing.TFAE A hnf).out 1 6 :)
    exact h3.mpr h2
  · rintro ⟨hd, hv⟩
    exact inferInstance

 

private theorem rlr_gen_step {A : Type u} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ x : Fin n → A, Ideal.span (Set.range x) = m)
    (M : Ideal (Polynomial A)) (hM : M.IsMaximal) :
    ∃ x : Fin (n + 1) → Polynomial A, Ideal.span (Set.range x) = M := by
  have hm : (M.comap Polynomial.C).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
  obtain ⟨x, hx⟩ := h _ hm
  let := Ideal.Quotient.field (M.comap Polynomial.C)
  let φ := Polynomial.mapRingHom (Ideal.Quotient.mk (M.comap Polynomial.C))
  have hφ : Function.Surjective φ :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hk : RingHom.ker φ = (M.comap Polynomial.C).map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hkM : RingHom.ker φ ≤ M := hk ▸ Ideal.map_comap_le
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (M.map φ)).principal
  have hgM : g ∈ M.map φ := by
    rw [hg]
    exact Submodule.mem_span_singleton_self g
  obtain ⟨G, hG, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hgM
  refine ⟨Fin.cons G fun i => Polynomial.C (x i), ?_⟩
  have h1 : Ideal.span (Set.range fun i => (Polynomial.C (x i) : Polynomial A)) =
      RingHom.ker φ := by
    rw [hk, ← hx, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Fin.range_cons, Ideal.span_insert, h1]
  refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hG) hkM) fun f hf => ?_
  have h2 : φ f ∈ Ideal.span {φ G} := by
    have h3 := Ideal.mem_map_of_mem φ hf
    rwa [hg] at h3
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨c, rfl⟩ := hφ c
  have h3 : f - c * G ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hc, sub_self]
  rw [← sub_add_cancel f (c * G), add_comm]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self G)) h3

private theorem rlr_gen_polynomial (k : Type u) [Field k] : ∀ (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) k)), m.IsMaximal →
    ∃ x : Fin n → MvPolynomial (Fin n) k, Ideal.span (Set.range x) = m
  | 0, m, hm => by
    refine ⟨fun i => i.elim0, ?_⟩
    have h0 : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
    have h1 := (Ring.isField_iff_maximal_bot.mp h0).eq_of_le hm.ne_top bot_le
    rw [Set.range_eq_empty, Ideal.span_empty, h1]
  | n + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have hm' : (m.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
    obtain ⟨x, hx⟩ := rlr_gen_step (rlr_gen_polynomial k n) _ hm'
    refine ⟨fun i => e.symm (x i), ?_⟩
    have h1 := congrArg (Ideal.map (e.symm : _ →+* MvPolynomial (Fin (n + 1)) k)) hx
    rw [Ideal.map_span, ← Set.range_comp] at h1
    refine h1.trans ?_
    exact Ideal.map_comap_of_surjective _ e.symm.surjective m

 

@[book "prop:rlr-polynomial-local"]
theorem rlr_polynomial_local (k : Type u) [Field k] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) k)) [hm : m.IsMaximal] :
    (∃ x : Fin n → MvPolynomial (Fin n) k, Ideal.span (Set.range x) = m) ∧
      RlrRegularLocal (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = n := by
  refine ⟨rlr_gen_polynomial k n m hm, inferInstance, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  have h1 := (nlst_polynomial_dimension.{u, u} k n).1.2 ⟨m, hm.isPrime⟩ hm
  rw [(prsp_height_eq _).2] at h1
  exact congrArg _ h1

 

 

@[book "def:rlr-regular-parameters"]
def RlrParameters {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ} (x : Fin d → A) :
    Prop :=
  ringKrullDim A = d ∧ Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A

private theorem rlr_image_span {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ} (x : Fin i → A)
    (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    rlrImage (Ideal.span (Set.range x)) =
      Submodule.span (IsLocalRing.ResidueField A) (Set.range fun j =>
        (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hy
    have h1 : y = ∑ j, c j • (⟨x j, hx j⟩ : IsLocalRing.maximalIdeal A) := by
      apply Subtype.ext
      rw [← hc, Submodule.coe_sum]
      rfl
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, ← algebraMap_smul (IsLocalRing.ResidueField A) (c j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨_, Ideal.subset_span ⟨j, rfl⟩, rfl⟩

private theorem rlr_span_le {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ} {x : Fin i → A}
    (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal A := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact hx j

private theorem rlr_dim_quot_span
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {i : ℕ}
    {x : Fin i → A} (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i := by
  classical
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
    rintro _ ⟨j, rfl⟩
    exact hx j)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h1
  refine h1.trans (add_le_add_right ?_ _)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := x)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact_mod_cast h2

private theorem rlr_indep_iff {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ}
    (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩) ↔
    Module.finrank (IsLocalRing.ResidueField A) (rlrImage (Ideal.span (Set.range x))) = i := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, rlr_image_span x hx, eq_comm]
  rfl

private theorem rlr_extend {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {i : ℕ}
    (x : Fin i → A) [IsLocalRing (A ⧸ Ideal.span (Set.range x))] :
    ∃ z : Fin (rlrEdim (A ⧸ Ideal.span (Set.range x))) → A,
      Ideal.span (Set.range (Fin.append x z)) = IsLocalRing.maximalIdeal A := by
  obtain ⟨w, hw⟩ := rlr_exists_gen (A ⧸ Ideal.span (Set.range x))
  choose z hz using fun j => Ideal.Quotient.mk_surjective (w j)
  refine ⟨z, ?_⟩
  have h1 := rlr_comap_max (A := A) (B := A ⧸ Ideal.span (Set.range x))
    Ideal.Quotient.mk_surjective
  have h2 : (Ideal.span (Set.range z)).map
      (algebraMap A (A ⧸ Ideal.span (Set.range x))) =
        IsLocalRing.maximalIdeal (A ⧸ Ideal.span (Set.range x)) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hw]
    exact congrArg (fun f => Ideal.span (Set.range f)) (funext hz)
  rw [← h2, Ideal.Quotient.algebraMap_eq,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h1
  rw [← h1, sup_comm, ← Ideal.span_union]
  congr 1
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact Or.inl ⟨j, rfl⟩
    · rw [Fin.append_right]
      exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd _ j, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd _ j, Fin.append_right _ _ _⟩

private theorem rlr_quotient_aux {A : Type u} [CommRing A] [IsRegularLocalRing A] {i : ℕ}
    (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    [IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) ∧
        ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i = ringKrullDim A,
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩),
      ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)].TFAE := by
  have h0 := rlr_local_quot (rlr_span_le hx)
  have h1 := rlr_edim_quot (Ideal.span (Set.range x))
  tfae_have 1 → 2 := by
    rintro ⟨hr, hd⟩
    rw [rlr_indep_iff]
    rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span (Set.range x))] at hd
    have h2 : rlrEdim (A ⧸ Ideal.span (Set.range x)) + i = rlrEdim A := by exact_mod_cast hd
    omega
  tfae_have 2 → 1 := by
    rw [rlr_indep_iff]
    intro h2
    rw [h2] at h1
    have h3 := rlr_dim_quot_span hx
    rw [rlr_dim_eq A, ← h1, Nat.cast_add] at h3
    have h4 := ENat.WithBot.add_le_add_natCast_right_iff.mp h3
    refine ⟨rlr_regular_of_le h4, ?_⟩
    rw [le_antisymm (rlr_dim_le _) h4, rlr_dim_eq A, ← h1, Nat.cast_add]
  tfae_have 2 → 3 := by
    rw [rlr_indep_iff]
    intro h2
    obtain ⟨z, hz⟩ := rlr_extend x
    refine ⟨_, z, ?_, hz⟩
    rw [rlr_dim_eq A, ← h1, h2, add_comm]
  tfae_have 3 → 2 := by
    rintro ⟨e, z, hd, hz⟩
    have hy : ∀ j, Fin.append x z j ∈ IsLocalRing.maximalIdeal A := fun j =>
      hz ▸ Ideal.subset_span ⟨j, rfl⟩
    have h2 := (rlr_span_iff _ hy).mp hz
    have h3 := linearIndependent_of_top_le_span_of_card_eq_finrank h2.ge (by
      rw [Fintype.card_fin]
      have h4 := (rlr_dim_eq A).symm.trans hd
      have h5 : rlrEdim A = i + e := by exact_mod_cast h4
      exact h5.symm)
    have h4 := h3.comp (Fin.castAdd e) (Fin.castAdd_injective i e)
    have h5 : ((fun l => (IsLocalRing.maximalIdeal A).toCotangent ⟨Fin.append x z l, hy l⟩) ∘
        Fin.castAdd e) = fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩ :=
      funext fun j => congrArg _ (Subtype.ext (Fin.append_left x z j))
    rwa [h5] at h4
  tfae_finish

 

@[book "prop:rlr-quotient"]
theorem rlr_quotient (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    (∀ (i : ℕ) (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A),
      [IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) ∧
          ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i = ringKrullDim A,
        LinearIndependent (IsLocalRing.ResidueField A)
          (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩),
        ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)].TFAE) ∧
    (∀ I : Ideal A, I ≤ IsLocalRing.maximalIdeal A → IsRegularLocalRing (A ⧸ I) →
      ∃ (i : ℕ) (x : Fin i → A), Ideal.span (Set.range x) = I ∧
        ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)) := by
  refine ⟨fun i x hx => rlr_quotient_aux x hx, fun I hI hr => ?_⟩
  let b := Module.finBasis (IsLocalRing.ResidueField A) (rlrImage I)
  have hb : ∀ j, ∃ y : IsLocalRing.maximalIdeal A, (y : A) ∈ I ∧
    (IsLocalRing.maximalIdeal A).toCotangent y = b j := fun j => (b j).2
  choose y hy hyb using hb
  have hli : LinearIndependent (IsLocalRing.ResidueField A)
      (fun j => (IsLocalRing.maximalIdeal A).toCotangent (y j)) := by
    simp only [hyb]
    exact b.linearIndependent.map' (rlrImage I).subtype (Submodule.ker_subtype _)
  have hT := rlr_quotient_aux (fun j => (y j : A)) fun j => (y j).2
  have h12 := hT.out 1 2
  have h23 := hT.out 2 3
  refine ⟨_, fun j => (y j : A), ?_, h23.mp hli⟩
  obtain ⟨hB, hd⟩ := h12.mpr hli
  have hle : Ideal.span (Set.range fun j => (y j : A)) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hy j
  have hdom := rlr_domain (A ⧸ Ideal.span (Set.range fun j => (y j : A)))
  refine le_antisymm hle fun a ha => ?_
  by_contra hna
  let q := Ideal.Quotient.mk (Ideal.span (Set.range fun j => (y j : A)))
  have h0 : q a ∈ nonZeroDivisors (A ⧸ Ideal.span (Set.range fun j => (y j : A))) :=
    mem_nonZeroDivisors_of_ne_zero fun h => hna (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor h0
  let f : ((A ⧸ Ideal.span (Set.range fun j => (y j : A))) ⧸ Ideal.span {q a}) →+* A ⧸ I :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hle) (by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [map_mul]
      have : Ideal.Quotient.factor hle (q a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [this, mul_zero])
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ (q c), rfl⟩
  have h2 := ringKrullDim_le_of_surjective f hf
  have h3 := rlr_edim_quot I
  have h4 := (add_le_add_left h2 1).trans h1
  rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span (Set.range fun j => (y j : A)))] at hd
  rw [rlr_dim_eq (A ⧸ I), rlr_dim_eq (A ⧸ Ideal.span (Set.range fun j => (y j : A)))] at h4
  have h5 : rlrEdim (A ⧸ Ideal.span (Set.range fun j => (y j : A))) +
    Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A := by exact_mod_cast hd
  have h6 : rlrEdim (A ⧸ I) + 1 ≤ rlrEdim (A ⧸ Ideal.span (Set.range fun j => (y j : A))) := by
    exact_mod_cast h4
  omega

 

@[book "cor:rlr-hypersurface"]
theorem rlr_hypersurface {A : Type u} [CommRing A] [IsRegularLocalRing A] {f : A}
    (hf : f ∈ IsLocalRing.maximalIdeal A) (h0 : f ≠ 0) :
    IsRegularLocalRing (A ⧸ Ideal.span {f}) ↔ f ∉ IsLocalRing.maximalIdeal A ^ 2 := by
  refine ⟨fun hr hf2 => ?_, fun h => (rlr_quot_regular hf h).1⟩
  have hd := rlr_domain A
  obtain ⟨_, h1⟩ := (rlr_cut (A := A)).2 f hf
  have h2 := h1.2 hf2
  have h3 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h0)
  rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span {f}), h2] at h3
  have h4 : rlrEdim A + 1 ≤ rlrEdim A := by exact_mod_cast h3
  omega

 

private theorem rlr_completion_dim (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal A) A) = ringKrullDim A := by
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  have h1 := AdicCompletion.maximalIdeal_eq_map (R := A)
  have hlo : (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A)).LiesOver
      (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))).symm⟩
  have h2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
  rw [← h1, Ideal.map_quotient_self] at h2
  have h3 : Nontrivial (AdicCompletion (IsLocalRing.maximalIdeal A) A ⧸
      IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [Ideal.height_bot, add_zero] at h2
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h2,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

 

@[book "prop:rlr-completion"]
theorem rlr_completion (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (IsRegularLocalRing A ↔
      IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ∧
    ∀ (_ : IsRegularLocalRing A)
      (_ : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A))
      (d : ℕ) (x : Fin d → A), RlrParameters x →
        RlrParameters fun i =>
          algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A) (x i) := by
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  refine ⟨?_, ?_⟩
  · rw [isRegularLocalRing_iff, isRegularLocalRing_iff, rlr_completion_dim,
      AdicCompletion.spanFinrank_maximalIdeal_eq]
  · rintro _ _ d x ⟨h1, h2⟩
    refine ⟨(rlr_completion_dim A).trans h1, ?_⟩
    rw [AdicCompletion.maximalIdeal_eq_map, ← h2, Ideal.map_span, ← Set.range_comp]
    rfl

open MvPolynomial

 

section Jacobian

variable {k : Type u} [Field k] {n m : ℕ}

 
noncomputable abbrev rlrPoint (a : Fin n → k) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun j => X j - C (a j))

 

noncomputable def rlrJacobian (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) :
    Matrix (Fin m) (Fin n) k :=
  Matrix.of fun i j => eval a (pderiv j (f i))

 
noncomputable def rlrGrad (a : Fin n → k) : MvPolynomial (Fin n) k →ₗ[k] (Fin n → k) where
  toFun f := fun j => eval a (pderiv j f)
  map_add' f g := by
    ext j
    simp
  map_smul' c f := by
    ext j
    simp

private theorem rlr_grad_mul (a : Fin n → k) (f g : MvPolynomial (Fin n) k) :
    rlrGrad a (f * g) = eval a g • rlrGrad a f + eval a f • rlrGrad a g := by
  ext j
  simp only [rlrGrad, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, map_add, map_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rlr_grad_X (a : Fin n → k) (i : Fin n) :
    rlrGrad a (X i - C (a i)) = Pi.single i 1 := by
  classical
  ext j
  change eval a (pderiv j (X i - C (a i))) = _
  rw [map_sub, pderiv_C, pderiv_X, sub_zero]
  by_cases h : i = j
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), map_zero]

private theorem rlr_eval_point (a : Fin n → k) {f : MvPolynomial (Fin n) k} (hf : f ∈ rlrPoint a) :
    eval a f = 0 := by
  have h : rlrPoint a ≤ RingHom.ker (eval a) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp
  exact h hf

 
theorem rlr_taylor (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f - C (eval a f) - ∑ j, C (rlrGrad a f j) * (X j - C (a j)) ∈ rlrPoint a ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : rlrGrad a (C c) = 0 := by
      ext j
      simp [rlrGrad]
    simp [h]
  | add p q hp hq =>
    have h : p + q - C (eval a (p + q)) - ∑ j, C (rlrGrad a (p + q) j) * (X j - C (a j)) =
        (p - C (eval a p) - ∑ j, C (rlrGrad a p j) * (X j - C (a j))) +
          (q - C (eval a q) - ∑ j, C (rlrGrad a q j) * (X j - C (a j))) := by
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have h1 : rlrGrad a (p * X i) = a i • rlrGrad a p + eval a p • Pi.single i 1 := by
      have h2 : (X i : MvPolynomial (Fin n) k) = (X i - C (a i)) + C (a i) := by ring
      have h3 : rlrGrad a (C (a i)) = 0 := by
        ext j
        simp [rlrGrad]
      rw [rlr_grad_mul, eval_X, h2, map_add, rlr_grad_X, h3, add_zero]
    have h2 : ∑ j, C (rlrGrad a (p * X i) j) * (X j - C (a j)) =
        C (a i) * ∑ j, C (rlrGrad a p j) * (X j - C (a j)) + C (eval a p) * (X i - C (a i)) := by
      rw [h1, Finset.mul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · exact fun h => absurd (Finset.mem_univ i) h
    have h3 : p * X i - C (eval a (p * X i)) - ∑ j, C (rlrGrad a (p * X i) j) * (X j - C (a j)) =
        (p - C (eval a p) - ∑ j, C (rlrGrad a p j) * (X j - C (a j))) * X i +
          (∑ j, C (rlrGrad a p j) * (X j - C (a j))) * (X i - C (a i)) := by
      rw [h2, map_mul, eval_X, map_mul]
      ring
    rw [h3]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    refine Ideal.mul_mem_mul (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_) ?_
    · exact Ideal.subset_span ⟨j, rfl⟩
    · exact Ideal.subset_span ⟨i, rfl⟩

private theorem rlr_mem_point (a : Fin n → k) {f : MvPolynomial (Fin n) k} :
    f ∈ rlrPoint a ↔ eval a f = 0 := by
  refine ⟨rlr_eval_point a, fun h => ?_⟩
  have h1 := Ideal.pow_le_self two_ne_zero (rlr_taylor a f)
  rw [h, map_zero, sub_zero] at h1
  rw [← sub_add_cancel f (∑ j, C (rlrGrad a f j) * (X j - C (a j)))]
  exact Ideal.add_mem _ h1 (Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

private theorem rlr_mem_point_sq
    (a : Fin n → k) {f : MvPolynomial (Fin n) k} (hf : f ∈ rlrPoint a) :
    f ∈ rlrPoint a ^ 2 ↔ rlrGrad a f = 0 := by
  constructor
  · intro h
    rw [pow_two] at h
    refine Submodule.mul_induction_on h (fun p hp q hq => ?_) fun p q hp hq => ?_
    · rw [rlr_grad_mul, rlr_eval_point a hp, rlr_eval_point a hq, zero_smul, zero_smul, add_zero]
    · rw [map_add, hp, hq, add_zero]
  · intro h
    have h1 := rlr_taylor a f
    rw [h, rlr_eval_point a hf] at h1
    simpa using h1

private theorem rlr_point_maximal (a : Fin n → k) : (rlrPoint a).IsMaximal := by
  have h : rlrPoint a = RingHom.ker (eval a) := by
    ext f
    exact rlr_mem_point a
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective (eval a) fun c => ⟨C c, eval_C c⟩

 

noncomputable abbrev rlrPointIdeal (I : Ideal (MvPolynomial (Fin n) k)) (a : Fin n → k) :
    Ideal (MvPolynomial (Fin n) k ⧸ I) :=
  (rlrPoint a).map (Ideal.Quotient.mk I)

private theorem rlr_pointIdeal_maximal {I : Ideal (MvPolynomial (Fin n) k)} {a : Fin n → k}
    (hI : ∀ f ∈ I, eval a f = 0) : (rlrPointIdeal I a).IsMaximal := by
  have := rlr_point_maximal a
  have h : RingHom.ker (Ideal.Quotient.mk I) ≤ rlrPoint a := by
    rw [Ideal.mk_ker]
    exact fun f hf => (rlr_mem_point a).mpr (hI f hf)
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective h

private theorem rlr_mem_pointIdeal {I : Ideal (MvPolynomial (Fin n) k)} {a : Fin n → k}
    (hI : ∀ f ∈ I, eval a f = 0) (f : MvPolynomial (Fin n) k) :
    Ideal.Quotient.mk I f ∈ rlrPointIdeal I a ↔ eval a f = 0 := by
  have h : I ≤ rlrPoint a := fun f hf => (rlr_mem_point a).mpr (hI f hf)
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_eq_left.mpr h, rlr_mem_point]

private theorem rlr_grad_span (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) (g : MvPolynomial (Fin n) k) (hg : g ∈ rlrPoint a) :
    g ∈ rlrPoint a ^ 2 ⊔ Ideal.span (Set.range f) ↔
      rlrGrad a g ∈ Submodule.span k (Set.range (rlrJacobian f a).row) := by
  have hrow : ∀ i, (rlrJacobian f a).row i = rlrGrad a (f i) := fun i => rfl
  have hfN : ∀ i, f i ∈ rlrPoint a := fun i => (rlr_mem_point a).mpr (ha i)
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
    rw [map_add, (rlr_mem_point_sq a (Ideal.pow_le_self two_ne_zero hu)).mp hu, zero_add, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul, rlr_grad_mul, ha i, zero_smul, zero_add, ← hrow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
    have h1 : ∑ i, C (c i) * f i ∈ Ideal.span (Set.range f) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h2 : g - ∑ i, C (c i) * f i ∈ rlrPoint a := Ideal.sub_mem _ hg
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hfN i))
    have h3 : g - ∑ i, C (c i) * f i ∈ rlrPoint a ^ 2 := by
      rw [rlr_mem_point_sq a h2, map_sub, sub_eq_zero, map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow, ← smul_eq_C_mul, map_smul]
    rw [← sub_add_cancel g (∑ i, C (c i) * f i)]
    exact Submodule.add_mem_sup h3 h1

private theorem rlr_edim_rank (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) (M : Ideal (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
    [hMp : M.IsMaximal] (hM : M = rlrPointIdeal (Ideal.span (Set.range f)) a) :
    rlrEdim (Localization.AtPrime M) + (rlrJacobian f a).rank = n := by
  let P := MvPolynomial (Fin n) k
  let A := Localization.AtPrime M
  let mA := IsLocalRing.maximalIdeal A
  have hmem : ∀ g : P, g ∈ rlrPoint a → algebraMap P A g ∈ mA := by
    intro g hg
    rw [IsScalarTower.algebraMap_apply P (P ⧸ Ideal.span (Set.range f)) A]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A M _).mpr ?_
    rw [hM]
    exact Ideal.mem_map_of_mem _ hg
  let ψ : (rlrPoint a).restrictScalars k →ₗ[k] mA.Cotangent :=
    { toFun := fun g => mA.toCotangent ⟨algebraMap P A g, hmem _ g.2⟩
      map_add' := fun g h => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (map_add _ _ _))
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
        exact congrArg _ (Subtype.ext (map_smul (IsScalarTower.toAlgHom k P A) c (g : P))) }
  have hsurj : ∀ (e : ℕ) (y : A), ∃ g : P, y - algebraMap P A g ∈ mA ^ e := by
    intro e y
    obtain ⟨b, hb⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow M A e).surjective
      (Ideal.Quotient.mk _ y)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] at hb
    exact ⟨g, Ideal.Quotient.eq.mp hb.symm⟩
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨y, rfl⟩ := mA.toCotangent_surjective y
    obtain ⟨g, hg⟩ := hsurj 2 (y : A)
    have h1 : algebraMap P A g ∈ mA := by
      have h2 := Ideal.sub_mem _ y.2 (Ideal.pow_le_self two_ne_zero hg)
      rwa [sub_sub_cancel] at h2
    rw [IsScalarTower.algebraMap_apply P (P ⧸ Ideal.span (Set.range f)) A,
      IsLocalization.AtPrime.to_map_mem_maximal_iff A M, hM] at h1
    have h2 := (rlr_mem_pointIdeal (I := Ideal.span (Set.range f)) (a := a) (by
      intro p hp
      refine rlr_eval_point a (Ideal.span_le.mpr ?_ hp)
      rintro _ ⟨i, rfl⟩
      exact (rlr_mem_point a).mpr (ha i)) g).mp h1
    refine ⟨⟨g, (rlr_mem_point a).mpr h2⟩, ?_⟩
    refine (mA.toCotangent_eq.mpr ?_).symm
    exact hg
  have hkerψ : ∀ g : (rlrPoint a).restrictScalars k, ψ g = 0 ↔
      rlrGrad a (g : P) ∈ Submodule.span k (Set.range (rlrJacobian f a).row) := by
    intro g
    rw [← rlr_grad_span f a ha g g.2]
    refine (mA.toCotangent_eq_zero _).trans ?_
    have h1 : (algebraMap P A (g : P) ∈ mA ^ 2) ↔
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (g : P)) ∈ M ^ 2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
        ← (IsLocalization.AtPrime.equivQuotMaximalIdealPow M A 2).map_eq_zero_iff]
      have h2 := IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk M A 2
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (g : P))
      exact iff_of_eq (congrArg (· = 0) h2.symm)
    refine h1.trans ?_
    rw [hM, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  let R := Submodule.span k (Set.range (rlrJacobian f a).row)
  let q : (rlrPoint a).restrictScalars k →ₗ[k] (Fin n → k) ⧸ R :=
    R.mkQ ∘ₗ (rlrGrad a).domRestrict _
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨y, rfl⟩ := R.mkQ_surjective y
    refine ⟨⟨∑ j, C (y j) * (X j - C (a j)), Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, ?_⟩
    refine congrArg R.mkQ ?_
    change rlrGrad a (∑ j, C (y j) * (X j - C (a j))) = y
    rw [map_sum]
    simp only [← smul_eq_C_mul, map_smul, rlr_grad_X]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hker : LinearMap.ker ψ = LinearMap.ker q := by
    ext g
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hkerψ]
    exact (Submodule.Quotient.mk_eq_zero R).symm
  let e₁ : mA.Cotangent ≃ₗ[k] _ := (ψ.quotKerEquivOfSurjective hψ).symm
  let e₂ := Submodule.quotEquivOfEq _ _ hker
  let e₃ := q.quotKerEquivOfSurjective hq
  let e : mA.Cotangent ≃ₗ[k] (Fin n → k) ⧸ R := e₁.trans (e₂.trans e₃)
  have hfin : Module.Finite k mA.Cotangent := Module.Finite.equiv e.symm
  have hk : Function.Surjective (algebraMap k (IsLocalRing.ResidueField A)) := by
    intro y
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨g, hg⟩ := hsurj 1 y
    rw [pow_one] at hg
    refine ⟨eval a g, ?_⟩
    rw [IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A)]
    refine Ideal.Quotient.eq.mpr ?_
    have h1 : algebraMap P A (g - C (eval a g)) ∈ mA := hmem _ ((rlr_mem_point a).mpr (by simp))
    rw [map_sub] at h1
    have h2 : algebraMap P A (C (eval a g)) = algebraMap k A (eval a g) :=
      (IsScalarTower.algebraMap_apply k P A _).symm
    rw [h2] at h1
    have h3 := Ideal.neg_mem_iff _ |>.mpr (Ideal.add_mem _ hg h1)
    rwa [show -(y - algebraMap P A g + (algebraMap P A g - algebraMap k A (eval a g))) =
      algebraMap k A (eval a g) - y by ring] at h3
  have hNA : IsNoetherianRing A := IsLocalization.isNoetherianRing M.primeCompl A inferInstance
  have hlen : (rlrEdim A : ℕ∞) = Module.finrank k mA.Cotangent := by
    rw [← Module.length_eq_finrank k mA.Cotangent]
    have _ : IsScalarTower k (IsLocalRing.ResidueField A) (RlrCotangent A) := by
      refine .of_algebraMap_smul fun c v => ?_
      rw [IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A), algebraMap_smul]
      exact algebraMap_smul A c v
    have h1 := Module.length_eq_of_surjective (S := k) (R := IsLocalRing.ResidueField A)
      (M := RlrCotangent A) hk
    refine Eq.trans ?_ h1.symm
    exact (Module.length_eq_finrank _ _).symm
  have h1 : rlrEdim A = Module.finrank k mA.Cotangent := by exact_mod_cast hlen
  have h2 := Submodule.finrank_quotient_add_finrank R
  rw [Module.finrank_fin_fun] at h2
  rw [Matrix.rank_eq_finrank_span_row]
  change rlrEdim A + _ = n
  rw [h1, e.finrank_eq]
  exact h2

 

@[book "lem:rlr-rank"]
theorem rlr_rank (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) :
    ∃ _ : (rlrPointIdeal (Ideal.span (Set.range f)) a).IsPrime,
      rlrEdim (Localization.AtPrime (rlrPointIdeal (Ideal.span (Set.range f)) a)) +
        (rlrJacobian f a).rank = n := by
  have hI : ∀ g ∈ Ideal.span (Set.range f), eval a g = 0 := by
    intro g hg
    refine rlr_eval_point a (Ideal.span_le.mpr ?_ hg)
    rintro _ ⟨i, rfl⟩
    exact (rlr_mem_point a).mpr (ha i)
  have hm := rlr_pointIdeal_maximal hI
  exact ⟨hm.isPrime, rlr_edim_rank f a ha _ rfl⟩

private theorem rlr_linear_part (f : MvPolynomial (Fin n) k) :
    homogeneousComponent 1 f = ∑ j, rlrGrad 0 f j • X j := by
  classical
  have h1 : ∀ j, rlrGrad 0 f j = f.coeff (Finsupp.single j 1) := by
    intro j
    change eval 0 (pderiv j f) = _
    rw [eval_zero]
    have h := coeff_pderiv (i := j) f 0
    rw [zero_add] at h
    refine h.trans ?_
    simp
  ext d
  rw [coeff_homogeneousComponent]
  have h2 : (∑ j, rlrGrad 0 f j • (X j : MvPolynomial (Fin n) k)).coeff d =
      ∑ j, if Finsupp.single j 1 = d then f.coeff (Finsupp.single j 1) else 0 := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_smul, coeff_X, h1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [h2]
  by_cases hd : d.degree = 1
  · obtain ⟨j, rfl⟩ : ∃ j, d = Finsupp.single j 1 := by
      have h3 : d ≠ 0 := by
        rintro rfl
        simp at hd
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h3
      have h4 : Finsupp.single j 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
      have h5 := congrArg Finsupp.degree (tsub_add_cancel_of_le h4)
      rw [map_add, Finsupp.degree_single, hd, Nat.add_eq_right, Finsupp.degree_eq_zero_iff] at h5
      have h6 := tsub_add_cancel_of_le h4
      rw [h5, zero_add] at h6
      exact ⟨j, h6.symm⟩
    rw [ite_eq_left hd, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact ite_eq_right fun h => hij (Finsupp.single_left_injective one_ne_zero h)
    · exact fun h => absurd (Finset.mem_univ j) h
  · rw [ite_eq_right hd]
    refine (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hd ?_).symm
    rw [← h, Finsupp.degree_single]

 

@[book "lem:rlr-linear"]
theorem rlr_linear (f : Fin m → MvPolynomial (Fin n) k) (hf : ∀ i, eval 0 (f i) = 0) :
    ∃ _ : ((Ideal.span (Set.range X)).map (Ideal.Quotient.mk (Ideal.span (Set.range f)))).IsPrime,
      rlrEdim (Localization.AtPrime
          ((Ideal.span (Set.range X)).map (Ideal.Quotient.mk (Ideal.span (Set.range f))))) +
        Module.finrank k (Submodule.span k (Set.range fun i => homogeneousComponent 1 (f i))) =
          n := by
  have h0 : rlrPoint (0 : Fin n → k) = Ideal.span (Set.range X) := by
    refine congrArg (fun g : Fin n → MvPolynomial (Fin n) k => Ideal.span (Set.range g)) ?_
    ext1 j
    simp
  have h1 := rlr_rank f 0 hf
  rw [rlrPointIdeal, h0, Matrix.rank_eq_finrank_span_row] at h1
  obtain ⟨hp, h1⟩ := h1
  refine ⟨hp, ?_⟩
  let L : (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k :=
    Fintype.linearCombination k (X : Fin n → MvPolynomial (Fin n) k)
  have hL : Function.Injective L := by
    have h2 : LinearIndependent k (X : Fin n → MvPolynomial (Fin n) k) := linearIndependent_X _ _
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp h2
  have h2 : (Submodule.span k (Set.range (rlrJacobian f 0).row)).map L =
      Submodule.span k (Set.range fun i => homogeneousComponent 1 (f i)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun g : Fin m → MvPolynomial (Fin n) k => Submodule.span k (Set.range g)) ?_
    ext1 i
    rw [rlr_linear_part]
    rfl
  rw [← h2, ← (Submodule.equivMapOfInjective L hL _).finrank_eq]
  exact h1

end Jacobian

section JacobianCriterion

variable {k : Type u} [Field k] {n m : ℕ}

private theorem rlr_edim_rank' (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : Ideal.span (Set.range f) = I)
    (ha : ∀ i, eval a (f i) = 0) (h : (rlrPointIdeal I a).IsPrime) :
    rlrEdim (Localization.AtPrime (rlrPointIdeal I a)) + (rlrJacobian f a).rank = n := by
  subst hI
  exact (rlr_rank f a ha).choose_spec

 

def RlrRegularAt (X : Set (Fin n → k)) (a : Fin n → k) : Prop :=
  ∃ _ : (rlrPointIdeal (vanishingIdeal k X) a).IsPrime,
    RlrRegularLocal (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))

private theorem rlr_local_dim [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (M : Ideal (nlstCoordinateRing X))
    [hM : M.IsMaximal] : ringKrullDim (Localization.AtPrime M) = d := by
  have hp : (vanishingIdeal k X).IsPrime := (nlst_varieties.2.2.2.1 X hX.1).mp hX
  have h1 := (nlst_catenary (k := k) (nlstCoordinateRing X)).1 ⟨M, hM.isPrime⟩
  have h2 : prspDim (nlstCoordinateRing X ⧸ M) = 0 := by
    let _ := Ideal.Quotient.field M
    exact ringKrullDim_eq_zero_of_field _
  rw [hd] at h1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)]
  have h3 := (prsp_height_eq (⟨M, hM.isPrime⟩ : PrimeSpectrum (nlstCoordinateRing X))).2
  rw [h3] at h1
  change ((M.height : ℕ∞) : WithBot ℕ∞) + prspDim (nlstCoordinateRing X ⧸ M) = d at h1
  rwa [h2, add_zero] at h1

 

@[book "thm:rlr-jacobian"]
theorem rlr_jacobian [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (f : Fin m → MvPolynomial (Fin n) k)
    (hf : Ideal.span (Set.range f) = vanishingIdeal k X) :
    d ≤ n ∧ ∀ a ∈ X, (rlrJacobian f a).rank ≤ n - d ∧
      (RlrRegularAt X a ↔ (rlrJacobian f a).rank = n - d) := by
  have h : ∀ a ∈ X, d + (rlrJacobian f a).rank ≤ n ∧
      (RlrRegularAt X a ↔ d + (rlrJacobian f a).rank = n) := by
    intro a ha
    have h1 : ∀ g ∈ vanishingIdeal k X, eval a g = 0 := by
      intro g hg
      have h2 := mem_vanishingIdeal_iff.mp hg a ha
      rwa [aeval_eq_eval] at h2
    have hm := rlr_pointIdeal_maximal h1
    have h2 := rlr_edim_rank' f a _ hf
      (fun i => h1 _ (by rw [← hf]; exact Ideal.subset_span ⟨i, rfl⟩)) hm.isPrime
    have h3 := rlr_local_dim hX hd (rlrPointIdeal (vanishingIdeal k X) a)
    have h4 := rlr_dim_le (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))
    have h5 := rlr_regular_iff (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))
    have h6 : RlrRegularAt X a ↔
        RlrRegularLocal (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a)) :=
      ⟨fun h => h.choose_spec, fun h => ⟨hm.isPrime, h⟩⟩
    rw [h6, h5, h3]
    rw [h3] at h4
    norm_cast at h4 ⊢
    omega
  obtain ⟨b, hb⟩ := hX.2.1
  have hdn := (h b hb).1
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := h a ha
  rw [h2]
  omega

private theorem rlr_rank_rows {l : ℕ} (A : Matrix (Fin m) (Fin l) k) {s : ℕ} (hs : s ≤ A.rank) :
    ∃ r : Fin s ↪ Fin m, LinearIndependent k (fun i => A.row (r i)) := by
  obtain ⟨κ, b, hb, h1, h2⟩ := exists_linearIndependent' k A.row
  have h3 : Finite κ := Finite.of_injective b hb
  let _ := Fintype.ofFinite κ
  have h4 : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, ← h1, finrank_span_eq_card h2]
  rw [h4] at hs
  obtain ⟨e⟩ : Nonempty (Fin s ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  exact ⟨e.trans ⟨b, hb⟩, h2.comp e e.injective⟩

private theorem rlr_rank_minor (A : Matrix (Fin m) (Fin n) k) (s : ℕ) :
    s ≤ A.rank ↔ ∃ (r : Fin s ↪ Fin m) (c : Fin s ↪ Fin n), (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := rlr_rank_rows A hs
    have h1 : (A.submatrix r id).transpose.rank = s := by
      rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
      exact (finrank_span_eq_card hr).trans (Fintype.card_fin s)
    obtain ⟨c, hc⟩ := rlr_rank_rows _ h1.ge
    refine ⟨r, c, ?_⟩
    have h2 : IsUnit (A.submatrix r c).transpose := Matrix.linearIndependent_row_iff_isUnit.mp hc
    have h3 := (Matrix.isUnit_iff_isUnit_det _).mp h2
    rw [Matrix.det_transpose] at h3
    exact h3.ne_zero
  · rintro ⟨r, c, h⟩
    have h1 : IsUnit (A.submatrix r c) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
    have h2 := Matrix.rank_of_isUnit _ h1
    rw [Fintype.card_fin] at h2
    rw [← h2]
    exact Matrix.rank_submatrix_le A r c

 

@[book "cor:rlr-singular-locus"]
theorem rlr_singular_locus [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (f : Fin m → MvPolynomial (Fin n) k)
    (hf : Ideal.span (Set.range f) = vanishingIdeal k X) :
    {a ∈ X | ¬ RlrRegularAt X a} ⊆ X ∧ NlstVariety {a ∈ X | ¬ RlrRegularAt X a} ∧
      {a ∈ X | ¬ RlrRegularAt X a} = {a | (∀ i, eval a (f i) = 0) ∧
        ∀ (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
          eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) = 0} := by
  obtain ⟨-, h1⟩ := rlr_jacobian hX hd f hf
  have h2 : ∀ a, a ∈ X ↔ ∀ i, eval a (f i) = 0 := by
    intro a
    have h3 := (nlst_varieties.1 X hX.1).2
    constructor
    · intro ha i
      have h4 : f i ∈ vanishingIdeal k X := by
        rw [← hf]
        exact Ideal.subset_span ⟨i, rfl⟩
      have h5 := mem_vanishingIdeal_iff.mp h4 a ha
      rwa [aeval_eq_eval] at h5
    · intro ha
      rw [← h3, mem_zeroLocus_iff]
      intro p hp
      rw [aeval_eq_eval]
      rw [← hf] at hp
      refine rlr_eval_point a (Ideal.span_le.mpr ?_ hp)
      rintro _ ⟨i, rfl⟩
      exact (rlr_mem_point a).mpr (ha i)
  have h3 : ∀ (a : Fin n → k) (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
      eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) =
        ((rlrJacobian f a).submatrix r c).det := by
    intro a r c
    rw [RingHom.map_det]
    rfl
  have h4 : {a ∈ X | ¬ RlrRegularAt X a} = {a | (∀ i, eval a (f i) = 0) ∧
        ∀ (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
          eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) = 0} := by
    ext a
    refine Iff.trans (and_congr_right fun ha => ?_) (and_congr_left fun _ => h2 a)
    have h5 := rlr_rank_minor (rlrJacobian f a) (n - d)
    have h6 : (¬ RlrRegularAt X a) ↔ ¬ n - d ≤ (rlrJacobian f a).rank := by
      rw [(h1 a ha).2]
      have := (h1 a ha).1
      omega
    rw [h6, h5]
    push Not
    exact forall_congr' fun r => forall_congr' fun c => by rw [h3]
  refine ⟨fun a ha => ha.1, ?_, h4⟩
  rw [h4]
  refine ⟨Ideal.span (Set.range f ∪ Set.range fun s : (Fin (n - d) ↪ Fin m) × (Fin (n - d) ↪ Fin n)
    => ((Matrix.of fun i j => pderiv j (f i)).submatrix s.1 s.2).det), ?_⟩
  ext a
  rw [zeroLocus_span]
  simp only [aeval_eq_eval, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h5, h6⟩ p (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · exact h5 i
    · exact h6 s.1 s.2
  · intro h5
    exact ⟨fun i => h5 _ (.inl ⟨i, rfl⟩), fun r c => h5 _ (.inr ⟨(r, c), rfl⟩)⟩

end JacobianCriterion

 

section Forms

private theorem rlr_eval_mem {R : Type u} [CommRing R] {d s : ℕ} {x : Fin d → R} {I K : Ideal R}
    (hx : ∀ i, x i ∈ I) {H : MvPolynomial (Fin d) R} (hH : H.IsHomogeneous s)
    (hK : ∀ e, H.coeff e ∈ K) : eval x H ∈ K * I ^ s := by
  rw [eval_eq]
  refine Ideal.sum_mem _ fun e he => Ideal.mul_mem_mul (hK e) ?_
  have h1 : e.degree = s := by
    by_contra h
    exact (mem_support_iff.mp he) (hH.coeff_eq_zero h)
  rw [← h1, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

private theorem rlr_exists_form {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) (s : ℕ) :
    ∀ y ∈ Ideal.span (Set.range x) ^ s,
      ∃ G : MvPolynomial (Fin d) R, G.IsHomogeneous s ∧ eval x G = y := by
  induction s with
  | zero => exact fun y _ => ⟨C y, isHomogeneous_C _ _, eval_C _⟩
  | succ s ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun p hp q hq => ?_) ?_
    · obtain ⟨G, hG, rfl⟩ := ih p hp
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hq
      refine ⟨G * ∑ i, C (c i) * X i, hG.mul ?_, ?_⟩
      · refine IsHomogeneous.sum _ _ _ fun i _ => ?_
        have h := (isHomogeneous_C (Fin d) (c i)).mul (isHomogeneous_X R i)
        rwa [zero_add] at h
      · simp [map_sum]
    · rintro _ _ ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', map_add _ _ _⟩

 
theorem rlr_step {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ} {x : Fin (d + 1) → A}
    (hx : RlrParameters x) :
    ∃ _ : IsRegularLocalRing (A ⧸ Ideal.span {x 0}),
      RlrParameters (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) ∧
      (∀ a, Ideal.Quotient.mk (Ideal.span {x 0}) a ∈
        IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x 0}) ↔ a ∈ IsLocalRing.maximalIdeal A) ∧
      IsLocalRing.maximalIdeal A =
        Ideal.span {x 0} ⊔ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
  obtain ⟨hd, hx⟩ := hx
  have h1 : IsLocalRing.maximalIdeal A =
      Ideal.span {x 0} ⊔ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
    rw [← hx, ← Ideal.span_union]
    refine congrArg _ ?_
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Fin.exists_fin_succ]
    exact or_congr eq_comm Iff.rfl
  have h0 : x 0 ∈ IsLocalRing.maximalIdeal A := by
    rw [← hx]
    exact Ideal.subset_span ⟨0, rfl⟩
  have h2 : x 0 ∉ IsLocalRing.maximalIdeal A ^ 2 := by
    intro h2
    have h3 : IsLocalRing.maximalIdeal A ≤ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
      refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      rw [smul_eq_mul, ← pow_two]
      refine h1.le.trans (sup_le ?_ le_sup_left)
      exact ((Ideal.span_singleton_le_iff_mem _).mpr h2).trans le_sup_right
    have h4 : Ideal.span (Set.range fun i : Fin d => x i.succ) = IsLocalRing.maximalIdeal A :=
      le_antisymm (h1.symm ▸ le_sup_right) h3
    have h5 := rlr_edim_le _ h4
    have h6 := rlr_dim_eq A
    rw [hd] at h6
    have h7 : d + 1 = rlrEdim A := by exact_mod_cast h6
    omega
  obtain ⟨h3, h4⟩ := rlr_quot_regular h0 h2
  have h5 := rlr_comap_max (A := A) (B := A ⧸ Ideal.span {x 0}) Ideal.Quotient.mk_surjective
  rw [Ideal.Quotient.algebraMap_eq] at h5
  refine ⟨h3, ⟨?_, ?_⟩, ?_, h1⟩
  · rw [hd] at h4
    push_cast at h4
    exact ENat.WithBot.add_le_add_one_right_iff.mp h4.le |>.antisymm
      (ENat.WithBot.add_le_add_one_right_iff.mp h4.ge)
  · apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    rw [h5, h1]
    have h6 : (Ideal.span (Set.range fun i : Fin d => x i.succ)).map
        (Ideal.Quotient.mk (Ideal.span {x 0})) =
          Ideal.span (Set.range fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) :=
      by
        rw [Ideal.map_span, ← Set.range_comp]
        rfl
    rw [← h6, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_comm]
  · intro a
    rw [← h5]
    rfl

 

def RlrForms (d : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (x : Fin d → A), RlrParameters x →
    ∀ (s : ℕ) (H : MvPolynomial (Fin d) A), H.IsHomogeneous s →
      eval x H ∈ IsLocalRing.maximalIdeal A ^ (s + 1) →
        ∀ e, H.coeff e ∈ IsLocalRing.maximalIdeal A

private theorem rlr_crux
    {d : ℕ} (IH : RlrForms.{u} d) {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {x : Fin (d + 1) → A} (hx : RlrParameters x) (s : ℕ) {y : A}
    (hy : x 0 * y ∈ IsLocalRing.maximalIdeal A ^ (s + 1)) :
    y ∈ IsLocalRing.maximalIdeal A ^ s := by
  obtain ⟨hB, hpar, hmem, hm⟩ := rlr_step hx
  have hdom := rlr_domain A
  let J : Ideal A := Ideal.span (Set.range fun i : Fin d => x i.succ)
  have hJm : J ≤ IsLocalRing.maximalIdeal A := hm.symm ▸ le_sup_right
  have hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i => hx.2 ▸ Ideal.subset_span ⟨i, rfl⟩
  have step : ∀ (N : ℕ) (w : A), x 0 * w ∈ J ^ N → ∃ z ∈ J ^ N, x 0 * (w - z) ∈ J ^ (N + 1) := by
    intro N w hw
    obtain ⟨G, hG, hGw⟩ := rlr_exists_form _ N _ hw
    have h1 : ∀ e, G.coeff e ∈ IsLocalRing.maximalIdeal A := by
      intro e
      rw [← hmem]
      have h2 := IH _ _ hpar N (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) (hG.map _) (by
        have h3 := (eval₂_comp_left (Ideal.Quotient.mk (Ideal.span {x 0})) (RingHom.id A)
          (fun i : Fin d => x i.succ) G)
        have h4 : eval (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ))
            (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) =
              Ideal.Quotient.mk (Ideal.span {x 0}) (eval (fun i : Fin d => x i.succ) G) := by
          rw [eval_map]
          exact h3.symm
        rw [h4, hGw, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))]
        exact Ideal.zero_mem _) e
      rwa [coeff_map] at h2
    have h2 : eval (fun i : Fin d => x i.succ) G ∈ IsLocalRing.maximalIdeal A * J ^ N :=
      rlr_eval_mem (fun i => Ideal.subset_span (Set.mem_range_self i)) hG h1
    rw [hGw, hm, Ideal.sup_mul, ← pow_succ'] at h2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h2
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    refine ⟨z, hz, ?_⟩
    have h3 : x 0 * (w - z) = v := by
      rw [mul_sub, ← huv]
      ring
    rwa [h3]
  have h1 : ∃ z ∈ IsLocalRing.maximalIdeal A ^ s, x 0 * (y - z) ∈ J ^ (s + 1) := by
    have h2 : ∀ t : ℕ, IsLocalRing.maximalIdeal A ^ (t + 1) ≤
        Ideal.span {x 0} * IsLocalRing.maximalIdeal A ^ t ⊔ J ^ (t + 1) := by
      intro t
      induction t with
      | zero =>
        rw [zero_add, pow_one, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
        exact hm.le
      | succ t ih =>
        rw [pow_succ' _ (t + 1)]
        nth_rewrite 1 [hm]
        rw [Ideal.sup_mul]
        refine sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)
        rw [Ideal.mul_sup, ← pow_succ' J (t + 1)]
        refine sup_le_sup_right ?_ _
        rw [mul_left_comm, pow_succ' _ t]
        exact Ideal.mul_mono_right (Ideal.mul_mono_left hJm)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h2 s hy)
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    refine ⟨z, hz, ?_⟩
    have h3 : x 0 * (y - z) = v := by
      rw [mul_sub, ← huv]
      ring
    rwa [h3]
  have h2 : ∀ N : ℕ, ∃ z ∈ IsLocalRing.maximalIdeal A ^ s, x 0 * (y - z) ∈ J ^ (s + 1 + N) := by
    intro N
    induction N with
    | zero => exact h1
    | succ N ih =>
      obtain ⟨z, hz, h3⟩ := ih
      obtain ⟨z', hz', h4⟩ := step _ _ h3
      refine ⟨z + z', Ideal.add_mem _ hz ?_, ?_⟩
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono hJm _ hz')
      · rw [← sub_sub]
        exact h4
  let K : Ideal A := Ideal.span {x 0} * IsLocalRing.maximalIdeal A ^ s
  have h3 : Ideal.Quotient.mk K (x 0 * y) = 0 := by
    have hK : K ≤ IsLocalRing.maximalIdeal A :=
      Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).mpr (hxm 0))
    have hloc := rlr_local_quot hK
    have h4 := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (A ⧸ K))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    rw [← Submodule.mem_bot (R := A ⧸ K), ← h4, Submodule.mem_iInf]
    intro N
    obtain ⟨z, hz, h5⟩ := h2 N
    have h6 : Ideal.Quotient.mk K (x 0 * y) = Ideal.Quotient.mk K (x 0 * (y - z)) := by
      refine Ideal.Quotient.eq.mpr ?_
      rw [show x 0 * y - x 0 * (y - z) = x 0 * z by ring]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz
    rw [h6]
    have h7 : x 0 * (y - z) ∈ IsLocalRing.maximalIdeal A ^ N :=
      Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono hJm _ h5)
    have h8 := Ideal.mem_map_of_mem (Ideal.Quotient.mk K) h7
    rw [Ideal.map_pow] at h8
    refine Ideal.pow_right_mono ?_ N h8
    rw [Ideal.map_le_iff_le_comap]
    exact (rlr_comap_max (A := A) (B := A ⧸ K) Ideal.Quotient.mk_surjective).ge
  obtain ⟨z, hz, h4⟩ := Ideal.mem_span_singleton_mul.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3)
  have h5 : x 0 ≠ 0 := by
    intro h0
    have h7 := hpar.1
    have h8 := hx.1
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, ringKrullDim_eq_of_ringEquiv (.quotientBot A),
      h8] at h7
    have h10 : d + 1 = d := by exact_mod_cast h7
    omega
  rwa [← mul_left_cancel₀ h5 h4]

private theorem rlr_forms_zero {A : Type u} [CommRing A] {I : Ideal A} {d : ℕ} {x : Fin d → A}
    {H : MvPolynomial (Fin d) A} (hH : H.IsHomogeneous 0) (hev : eval x H ∈ I ^ (0 + 1))
    (e : Fin d →₀ ℕ) : H.coeff e ∈ I := by
  classical
  have h1 : H = C (H.coeff 0) := by
    rw [← mem_homogeneousSubmodule, homogeneousSubmodule_zero, Submodule.mem_one] at hH
    obtain ⟨c, rfl⟩ := hH
    rw [algebraMap_eq, coeff_zero_C]
  rw [h1, eval_C, zero_add, pow_one] at hev
  rw [h1, coeff_C]
  split_ifs
  · exact hev
  · exact Ideal.zero_mem _

private theorem rlr_forms : ∀ d : ℕ, RlrForms.{u} d := by
  intro d
  induction d with
  | zero =>
    intro A _ _ x hx s H hH hev e
    have h1 : e = 0 := Subsingleton.elim _ _
    subst h1
    cases s with
    | zero => exact rlr_forms_zero hH hev 0
    | succ s =>
      rw [hH.coeff_eq_zero (by simp)]
      exact Ideal.zero_mem _
  | succ d IH =>
    intro A _ _ x hx s
    obtain ⟨hB, hpar, hmem, hm⟩ := rlr_step hx
    have hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i => hx.2 ▸ Ideal.subset_span ⟨i, rfl⟩
    induction s with
    | zero =>
      exact fun H hH hev => rlr_forms_zero hH hev
    | succ s ihs =>
      intro H hH hev
      let p := finSuccEquiv A d H
      let G := p.coeff 0
      let H' := (finSuccEquiv A d).symm p.divX
      have hG : G.IsHomogeneous (s + 1) :=
        hH.finSuccEquiv_coeff_isHomogeneous 0 (s + 1) (zero_add _)
      have hH'c : ∀ (i : ℕ) (e : Fin d →₀ ℕ), H'.coeff (e.cons i) = H.coeff (e.cons (i + 1)) := by
        intro i e
        rw [← finSuccEquiv_coeff_coeff, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply,
          Polynomial.coeff_divX]
      have hdeg : ∀ (i : ℕ) (e : Fin d →₀ ℕ), (e.cons i).degree = i + e.degree := by
        intro i e
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
        simp
      have hH' : H'.IsHomogeneous s := by
        intro e he
        rw [← Finsupp.cons_tail e, hH'c] at he
        have h1 : (e.tail.cons (e 0 + 1)).degree = s + 1 := by
          by_contra h
          exact he (hH.coeff_eq_zero h)
        have h2 := hdeg (e 0) e.tail
        rw [Finsupp.cons_tail] at h2
        rw [hdeg] at h1
        have h3 : Finsupp.weight 1 e = e.degree :=
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).symm
        rw [h3]
        omega
      have hevH : eval x H = x 0 * eval x H' + eval (fun i : Fin d => x i.succ) G := by
        have h1 : ∀ F, eval x F = Polynomial.eval (x 0) (Polynomial.map
            (eval fun i : Fin d => x i.succ) (finSuccEquiv A d F)) := by
          intro F
          rw [← eval_eq_eval_mv_eval']
          exact congrArg (fun v => eval v F) (Fin.cons_self_tail x).symm
        rw [h1 H, h1 H', AlgEquiv.apply_symm_apply]
        change Polynomial.eval (x 0) (Polynomial.map _ p) = _
        conv_lhs => rw [← Polynomial.divX_mul_X_add p]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_comm]
      have hGc : ∀ e, G.coeff e ∈ IsLocalRing.maximalIdeal A := by
        intro e
        rw [← hmem]
        have h2 := IH _ _ hpar (s + 1) (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) (hG.map _) (by
          have h3 := (eval₂_comp_left (Ideal.Quotient.mk (Ideal.span {x 0})) (RingHom.id A)
            (fun i : Fin d => x i.succ) G)
          have h4 : eval (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ))
              (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) =
                Ideal.Quotient.mk (Ideal.span {x 0}) (eval x H) := by
            rw [eval_map, hevH, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), zero_add]
            exact h3.symm
          rw [h4]
          have h5 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {x 0})) hev
          rw [Ideal.map_pow] at h5
          refine Ideal.pow_right_mono ?_ _ h5
          rw [Ideal.map_le_iff_le_comap]
          exact fun a ha => (hmem a).mpr ha) e
        rwa [coeff_map] at h2
      have h1 : eval (fun i : Fin d => x i.succ) G ∈ IsLocalRing.maximalIdeal A ^ (s + 1 + 1) := by
        rw [pow_succ']
        exact rlr_eval_mem (fun i => hxm i.succ) hG hGc
      have h2 : x 0 * eval x H' ∈ IsLocalRing.maximalIdeal A ^ (s + 1 + 1) := by
        have h3 := Ideal.sub_mem _ hev h1
        rwa [hevH, add_sub_cancel_right] at h3
      have h3 := ihs H' hH' (rlr_crux IH hx _ h2)
      intro e
      rw [← Finsupp.cons_tail e]
      cases e 0 with
      | zero =>
        rw [← finSuccEquiv_coeff_coeff]
        exact hGc _
      | succ i =>
        rw [← hH'c]
        exact h3 _

end Forms

section GradedRing

variable {A : Type u} [CommRing A]

 
noncomputable def rlrClass (I : Ideal A) (n : ℕ) : ↥(I ^ n) →ₗ[A] acmpGraded I where
  toFun a := Ideal.Quotient.mk _ ⟨Polynomial.monomial n (a : A), reesAlgebra.monomial_mem.mpr a.2⟩
  map_add' a b := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add _ _ _))
  map_smul' c a := by
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) ((Ideal.Quotient.mkₐ A (I.map (algebraMap A
      (reesAlgebra I)))).toLinearMap.map_smul c ⟨Polynomial.monomial n (a : A),
        reesAlgebra.monomial_mem.mpr a.2⟩)
    exact (Polynomial.smul_monomial c n (a : A)).symm

 
noncomputable def rlrPiece (I : Ideal A) (n : ℕ) : Submodule A (acmpGraded I) :=
  LinearMap.range (rlrClass I n)

private theorem rlr_class_eq_zero {I : Ideal A} {n : ℕ} {a : ↥(I ^ n)} (h : rlrClass I n a = 0) :
    (a : A) ∈ I ^ (n + 1) := by
  have h1 := (mem_map_algebraMap_reesAlgebra_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h) n
  rwa [Polynomial.coeff_monomial_same] at h1

private theorem rlr_rees_coeff
    {I : Ideal A} {d : ℕ} (x : Fin d → I) (H : MvPolynomial (Fin d) A) (n : ℕ) :
    ((aeval (fun i => (⟨Polynomial.monomial 1 (x i : A), reesAlgebra.monomial_mem.mpr (by
      rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)) H : reesAlgebra I) : Polynomial A).coeff n =
      eval (fun i => (x i : A)) (homogeneousComponent n H) := by
  have h0 := comp_aeval_apply (fun i => (⟨Polynomial.monomial 1 (x i : A),
    reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I))
      (reesAlgebra I).val H
  refine (congrArg (fun p : Polynomial A => p.coeff n) h0).trans ?_
  induction H using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    have h1 : aeval (fun i => ((reesAlgebra I).val (⟨Polynomial.monomial 1 (x i : A),
        reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)))
          (monomial e a) =
        Polynomial.monomial e.degree (a * e.prod fun i k => (x i : A) ^ k) := by
      rw [aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, mul_assoc]
      refine congrArg _ ?_
      rw [Finsupp.prod, Finsupp.prod, map_prod, Finsupp.degree_apply,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (Polynomial.monomial 1 (x i : A)) ^ e i = _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_pow, Polynomial.C_pow]
    refine (congrArg (fun p : Polynomial A => p.coeff n) h1).trans ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : e.degree = n
    · rw [ite_eq_left h, ite_eq_left h.symm, eval_monomial]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  | add p q hp hq =>
    have hp' := hp (comp_aeval_apply _ _ p)
    have hq' := hq (comp_aeval_apply _ _ q)
    simp only [map_add, Polynomial.coeff_add] at hp' hq' ⊢
    rw [hp', hq']

 

noncomputable def rlrToGraded {I : Ideal A} {d : ℕ} (x : Fin d → I) :
    MvPolynomial (Fin d) (A ⧸ I) →ₐ[A ⧸ I] acmpGraded I :=
  aeval fun i => rlrClass I 1 ⟨x i, by rw [pow_one]; exact (x i).2⟩

private theorem rlr_toGraded_map
    {I : Ideal A} {d : ℕ} (x : Fin d → I) (H : MvPolynomial (Fin d) A) :
    rlrToGraded x (map (Ideal.Quotient.mk I) H) = Ideal.Quotient.mk _
      (aeval (fun i => (⟨Polynomial.monomial 1 (x i : A), reesAlgebra.monomial_mem.mpr (by
        rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)) H) := by
  rw [rlrToGraded, ← Ideal.Quotient.algebraMap_eq, aeval_map_algebraMap]
  exact (comp_aeval_apply _ (Ideal.Quotient.mkₐ A (I.map (algebraMap A (reesAlgebra I)))) H).symm

private theorem rlr_toGraded_form
    {I : Ideal A} {d n : ℕ} (x : Fin d → I) {G : MvPolynomial (Fin d) A}
    (hG : G.IsHomogeneous n) (h : eval (fun i => (x i : A)) G ∈ I ^ n) :
    rlrToGraded x (map (Ideal.Quotient.mk I) G) =
      rlrClass I n ⟨eval (fun i => (x i : A)) G, h⟩ := by
  rw [rlr_toGraded_map]
  refine congrArg _ (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)))
  rw [rlr_rees_coeff, homogeneousComponent_of_mem hG, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hj : j = n
  · rw [ite_eq_left hj, ite_eq_left hj.symm]
  · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), map_zero]

private theorem rlr_form_mem {I : Ideal A} {d n : ℕ} (x : Fin d → I) {G : MvPolynomial (Fin d) A}
    (hG : G.IsHomogeneous n) : eval (fun i => (x i : A)) G ∈ I ^ n := by
  have h := rlr_eval_mem (K := ⊤) (fun i => (x i).2) hG fun _ => trivial
  rwa [Ideal.top_mul] at h

private theorem rlr_toGraded_surjective {I : Ideal A} {d : ℕ} (x : Fin d → I)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = I) :
    Function.Surjective (rlrToGraded x) := by
  have h1 : ∀ n (a : ↥(I ^ n)), rlrClass I n a ∈ (rlrToGraded x).range := by
    rintro n ⟨a, ha⟩
    obtain ⟨G, hG, rfl⟩ := rlr_exists_form (fun i => (x i : A)) n a (by rwa [hx])
    exact ⟨_, rlr_toGraded_form x hG ha⟩
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h2 := congrArg (Ideal.Quotient.mk (I.map (algebraMap A (reesAlgebra I))))
    (reesAlgebra.as_sum_support f)
  rw [map_sum] at h2
  have h3 : Ideal.Quotient.mk (I.map (algebraMap A (reesAlgebra I))) f ∈ (rlrToGraded x).range := by
    rw [h2]
    exact Subalgebra.sum_mem _ fun i _ => h1 i ⟨_, (mem_reesAlgebra_iff I _).mp f.2 i⟩
  exact h3

private theorem rlr_map_component {I : Ideal A} {d n : ℕ} (H : MvPolynomial (Fin d) A)
    (hH : (map (Ideal.Quotient.mk I) H).IsHomogeneous n) :
    map (Ideal.Quotient.mk I) (homogeneousComponent n H) = map (Ideal.Quotient.mk I) H := by
  ext e
  rw [coeff_map, coeff_homogeneousComponent]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, hH.coeff_eq_zero h]

private theorem rlr_toGraded_iso [IsRegularLocalRing A] {d : ℕ} (hd : ringKrullDim A = d)
    (x : Fin d → IsLocalRing.maximalIdeal A)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A) :
    Function.Bijective (rlrToGraded x) ∧
      ∀ n p, p.IsHomogeneous n ↔ rlrToGraded x p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n := by
  have hinj : Function.Injective (rlrToGraded x) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨H, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
    rw [rlr_toGraded_map] at hp
    have h1 := (mem_map_algebraMap_reesAlgebra_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    ext e
    have h2 := h1 e.degree
    rw [rlr_rees_coeff] at h2
    have h3 := rlr_forms d A (fun i => (x i : A)) ⟨hd, hx⟩ e.degree _
      (homogeneousComponent_isHomogeneous _ _) h2 e
    rw [coeff_homogeneousComponent, ite_eq_left rfl] at h3
    rw [coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  refine ⟨⟨hinj, rlr_toGraded_surjective x hx⟩, fun n p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨H, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
    rw [← rlr_map_component H hp]
    have h1 := homogeneousComponent_isHomogeneous n H
    exact ⟨_, (rlr_toGraded_form x h1 (rlr_form_mem x h1)).symm⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨G, hG, rfl⟩ := rlr_exists_form (fun i => (x i : A)) n a (by rwa [hx])
    rw [← rlr_toGraded_form x hG ha] at h
    rw [← hinj h]
    exact hG.map _

 

@[book "thm:rlr-graded"]
theorem rlr_graded (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (d : ℕ)
    (hd : ringKrullDim A = d) :
    (RlrRegularLocal A ↔
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        ∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
    (RlrRegularLocal A → ∀ x : Fin d → IsLocalRing.maximalIdeal A,
      Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A →
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        (∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
          ∀ i, φ (X i) = rlrClass (IsLocalRing.maximalIdeal A) 1
            ⟨x i, by rw [pow_one]; exact (x i).2⟩) := by
  have h2 : RlrRegularLocal A → ∀ x : Fin d → IsLocalRing.maximalIdeal A,
      Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A →
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        (∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
          ∀ i, φ (X i) = rlrClass (IsLocalRing.maximalIdeal A) 1
            ⟨x i, by rw [pow_one]; exact (x i).2⟩ := by
    intro hr x hx
    obtain ⟨h3, h4⟩ := rlr_toGraded_iso hd x hx
    exact ⟨AlgEquiv.ofBijective _ h3, h4, fun i => aeval_X _ i⟩
  refine ⟨⟨fun hr => ?_, ?_⟩, h2⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin d → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A := by
      have h3 : rlrEdim A = d := by
        have h4 := rlr_dim_eq A
        rw [hd] at h4
        exact_mod_cast h4.symm
      subst h3
      exact rlr_exists_gen A
    obtain ⟨φ, h3, -⟩ := h2 hr (fun i => ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩) hx
    exact ⟨φ, h3⟩
  · rintro ⟨φ, hφ⟩
    have h3 : ∀ i, ∃ y : IsLocalRing.maximalIdeal A, rlrClass (IsLocalRing.maximalIdeal A) 1
        ⟨y, by rw [pow_one]; exact y.2⟩ = φ (X i) := by
      intro i
      obtain ⟨⟨y, hy⟩, h⟩ := (hφ 1 _).mp (isHomogeneous_X _ i)
      exact ⟨⟨y, by rwa [pow_one] at hy⟩, h⟩
    choose y hy using h3
    have h4 : IsLocalRing.maximalIdeal A ≤ Ideal.span (Set.range fun i => (y i : A)) := by
      refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      intro a ha
      obtain ⟨p, hp⟩ := φ.surjective (rlrClass (IsLocalRing.maximalIdeal A) 1
        ⟨a, by rwa [pow_one]⟩)
      have h5 : p ∈ homogeneousSubmodule (Fin d) (A ⧸ IsLocalRing.maximalIdeal A) 1 :=
        (hφ 1 p).mpr ⟨_, hp.symm⟩
      rw [homogeneousSubmodule_one_eq_span_X] at h5
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h5
      choose b hb using fun i => Ideal.Quotient.mk_surjective (c i)
      have h6 : ∑ i, b i * (y i : A) ∈ IsLocalRing.maximalIdeal A ^ 1 := by
        rw [pow_one]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (y i).2
      have h7 : rlrClass (IsLocalRing.maximalIdeal A) 1 ⟨∑ i, b i * (y i : A), h6⟩ = φ p := by
        rw [← hc, map_sum]
        have h8 : (⟨∑ i, b i * (y i : A), h6⟩ : ↥(IsLocalRing.maximalIdeal A ^ 1)) =
            ∑ i, b i • ⟨(y i : A), by rw [pow_one]; exact (y i).2⟩ := by
          refine Subtype.ext ?_
          rw [AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [h8, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hy, map_smul, ← hb i]
        exact (algebraMap_smul (A ⧸ IsLocalRing.maximalIdeal A) (b i) (φ (X i))).symm
      rw [hp, ← sub_eq_zero, ← map_sub] at h7
      have h8 := rlr_class_eq_zero h7
      have h9 : a = ∑ i, b i * (y i : A) - (∑ i, b i * (y i : A) - a) := by ring
      rw [h9]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [smul_eq_mul, ← pow_two]
        exact h8
    have h5 : Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A := by
      refine le_antisymm ?_ h4
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (y i).2
    refine rlr_regular_of_le ?_
    rw [hd]
    exact_mod_cast rlr_edim_le _ h5

end GradedRing

section Lengths

private theorem rlr_length_step {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ}
    {x : Fin (d + 1) → A} (hx : RlrParameters x) (n : ℕ)
    [IsRegularLocalRing (A ⧸ Ideal.span {x 0})] :
    Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) =
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) +
        Module.length (A ⧸ Ideal.span {x 0}) ((A ⧸ Ideal.span {x 0}) ⧸
          IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x 0}) ^ (n + 1)) := by
  let B := A ⧸ Ideal.span {x 0}
  have hx0 : x 0 ∈ IsLocalRing.maximalIdeal A := hx.2 ▸ Ideal.subset_span ⟨0, rfl⟩
  have hcomap := rlr_comap_max (A := A) (B := B) Ideal.Quotient.mk_surjective
  have hmap : IsLocalRing.maximalIdeal B ^ (n + 1) =
      (IsLocalRing.maximalIdeal A ^ (n + 1)).map (Ideal.Quotient.mk (Ideal.span {x 0})) := by
    rw [Ideal.map_pow, ← hcomap]
    exact congrArg (· ^ (n + 1))
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
  have hmemB : ∀ a : A,
      Ideal.Quotient.mk (Ideal.span {x 0}) a ∈ IsLocalRing.maximalIdeal B ^ (n + 1) ↔
      a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ⊔ Ideal.span {x 0} := by
    intro a
    rw [hmap, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
  let f : (A ⧸ IsLocalRing.maximalIdeal A ^ n) →ₗ[A] (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) :=
    Submodule.mapQ _ _ (LinearMap.mulLeft A (x 0)) fun a ha => by
      change x 0 * a ∈ IsLocalRing.maximalIdeal A ^ (n + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx0 ha
  let g : (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) →ₗ[A]
      (B ⧸ IsLocalRing.maximalIdeal B ^ (n + 1)) :=
    Submodule.liftQ _
      (((Submodule.mkQ (IsLocalRing.maximalIdeal B ^ (n + 1))).restrictScalars A).comp
        (Submodule.mkQ (Ideal.span {x 0}))) fun a ha => by
        refine (Submodule.Quotient.mk_eq_zero _).mpr ((hmemB a).mpr (Submodule.mem_sup_left ha))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    have h1 : x 0 * a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp ha
    exact (Submodule.Quotient.mk_eq_zero _).mpr (rlr_crux (rlr_forms d) hx n h1)
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ b
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  have hfg : Function.Exact f g := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    have h1 : g (Submodule.mkQ _ a) = 0 ↔
        a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ⊔ Ideal.span {x 0} :=
      (Submodule.Quotient.mk_eq_zero _).trans (hmemB a)
    rw [h1]
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      change x 0 * c - (u + c * x 0) ∈ IsLocalRing.maximalIdeal A ^ (n + 1)
      rw [show x 0 * c - (u + c * x 0) = -u by ring]
      exact Ideal.neg_mem_iff _ |>.mpr hu
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
      have h2 : x 0 * c - a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) :=
        (Submodule.Quotient.eq _).mp hc
      rw [show a = -(x 0 * c - a) + c * x 0 by ring]
      exact Submodule.add_mem_sup (Ideal.neg_mem_iff _ |>.mpr h2)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  rw [Module.length_eq_add_of_exact f g hf hg hfg]
  congr 1
  exact Module.length_eq_of_surjective (S := A) (R := B) Ideal.Quotient.mk_surjective

private theorem rlr_length_one (A : Type u) [CommRing A] [IsLocalRing A] :
    Module.length A (A ⧸ IsLocalRing.maximalIdeal A) = 1 := by
  have h := isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal A))
  exact Module.length_eq_one _ _

private theorem rlr_length_aux
    : ∀ (d : ℕ) (A : Type u) [CommRing A] [IsRegularLocalRing A] (x : Fin d → A),
    RlrParameters x → ∀ n : ℕ,
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) = ((n + d).choose d : ℕ) := by
  intro d
  induction d with
  | zero =>
    intro A _ _ x hx n
    have h1 : IsLocalRing.maximalIdeal A = ⊥ := by
      rw [← hx.2, Set.range_eq_empty, Ideal.span_empty]
    have h2 : IsLocalRing.maximalIdeal A ^ (n + 1) = IsLocalRing.maximalIdeal A := by
      rw [h1, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero n)]
    rw [h2, rlr_length_one, Nat.choose_zero_right, Nat.cast_one]
  | succ d IH =>
    intro A _ _ x hx n
    obtain ⟨hB, hpar, -, -⟩ := rlr_step hx
    induction n with
    | zero => rw [zero_add, pow_one, rlr_length_one, zero_add, Nat.choose_self, Nat.cast_one]
    | succ n ihn =>
      rw [rlr_length_step hx, ihn, IH _ _ hpar, ← Nat.cast_add]
      congr 1
      rw [show n + 1 + (d + 1) = (n + (d + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm,
        show n + 1 + d = n + (d + 1) by omega]

 

@[book "cor:rlr-lengths"]
theorem rlr_lengths (A : Type u) [CommRing A] [IsRegularLocalRing A] (d : ℕ)
    (hd : ringKrullDim A = d) :
    (∀ n ≥ 1, Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) =
      ((n + d - 1).choose d : ℕ)) ∧
      hsamMultiplicity (IsLocalRing.maximalIdeal A) A = 1 := by
  have h3 : rlrEdim A = d := by
    have h4 := rlr_dim_eq A
    rw [hd] at h4
    exact_mod_cast h4.symm
  have h4 : ∃ x : Fin d → A, RlrParameters x := by
    obtain ⟨x, hx⟩ := rlr_exists_gen A
    subst h3
    exact ⟨x, hd, hx⟩
  obtain ⟨x, hx⟩ := h4
  have h1 : ∀ n ≥ 1, Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) =
      ((n + d - 1).choose d : ℕ) := by
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [rlr_length_aux d A x hx n]
    congr 2
    omega
  refine ⟨h1, ?_⟩
  have h5 : hsamDelta A = d := by
    have h6 := (hsam_dimension (A := A)).1.trans (hsam_dimension (A := A)).2
    rw [prspDim, hd] at h6
    exact_mod_cast h6.symm
  have hfac : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have h7 : hsamPoly (IsLocalRing.maximalIdeal A) A =
      Polynomial.C ((d.factorial : ℚ)⁻¹) * ascPochhammer ℚ d := by
    refine hsam_eventually_unique (hsam_poly_spec hsam_maximal_def) ⟨1, fun n hn => ?_⟩
    have h8 : hsamLength (IsLocalRing.maximalIdeal A) A n = (n + d - 1).choose d := by
      rw [hsamLength, smul_eq_mul, Ideal.mul_top, h1 n hn]
      rfl
    change ((hsamLength (IsLocalRing.maximalIdeal A) A n : ℕ) : ℚ) = _
    rw [h8, Polynomial.eval_mul, Polynomial.eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, inv_mul_cancel_left₀ hfac]
  have h8 : (ascPochhammer ℚ d).coeff d = 1 := by
    have h9 := monic_ascPochhammer ℚ d
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ascPochhammer_natDegree] at h9
    exact h9
  rw [hsamMultiplicity, h5, h7, Polynomial.coeff_C_mul, h8, mul_one, mul_inv_cancel₀ hfac]

end Lengths

 

 

@[book "def:rlr-regular-ring"]
abbrev RlrRegularRing (A : Type u) [CommRing A] : Prop := IsRegularRing A

 

theorem rlr_regular_ring_iff (A : Type u) [CommRing A] :
    RlrRegularRing A ↔ IsNoetherianRing A ∧
      ∀ (p : Ideal A) [p.IsPrime], RlrRegularLocal (Localization.AtPrime p) :=
  ⟨fun h => ⟨inferInstance, isRegularRing_iff.mp h⟩, fun ⟨_, h⟩ => isRegularRing_iff.mpr h⟩

 

@[book "prop:rlr-polynomial"]
theorem rlr_polynomial :
    (∀ (A : Type u) [CommRing A], RlrRegularRing A → RlrRegularRing (Polynomial A)) ∧
      (∀ (k : Type u) [Field k] (n : ℕ), RlrRegularRing (MvPolynomial (Fin n) k)) ∧
      ∀ n : ℕ, RlrRegularRing (MvPolynomial (Fin n) ℤ) :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance, fun _ => inferInstance⟩

end Math3.A7
```
-/

/-!
## A7 Chapter 12: Flatness

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch12Flatness.lean) · 24 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 12 of A7 Commutative Algebra. A flat module is Mathlib's `Module.Flat`, a
faithfully flat module is `Module.FaithfullyFlat`, and a faithfully flat ring map is
`RingHom.FaithfullyFlat`. The Fitting ideals of a finitely generated module are defined here from a
list of generators, and the proposition of Chapter 2 on these ideals is stated here too. The
dimension formula uses Chapter 7, the completion comes from Chapter 8, and Hilbert polynomials come
from Chapter 9.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Math3.A7.Ch01PrimeSpectrum
import Math3.A7.Ch07PrincipalIdealTheorem
import Math3.A7.Ch08Completion
import Math3.A7.Ch09HilbertSamuel

 

namespace Math3.A7

universe u v w

 

 

@[book "def:flt-flat-hom"]
abbrev FltFlatHom {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  φ.Flat

 

 

noncomputable def fltMu {A : Type u} (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) : TensorProduct A I M →ₗ[A] M :=
  TensorProduct.lift ((LinearMap.lsmul A M).comp I.subtype)

private theorem fltMu_tmul {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) (a : I) (x : M) : fltMu M I (a ⊗ₜ x) = (a : A) • x := by
  simp [fltMu]

 

@[book "thm:flt-ideal-criterion"]
theorem flt_ideal_criterion (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ I : Ideal A, Function.Injective (fltMu M I),
      ∀ I : Ideal A, I.FG → Function.Injective (fltMu M I)] := by
  tfae_have 1 → 2 := by
    intro h I
    have h2 := (Module.Flat.iff_rTensor_injective' (R := A) (M := M)).mp h I
    have : fltMu M I = (TensorProduct.lid A M).toLinearMap ∘ₗ I.subtype.rTensor M := by
      ext a x
      simp [fltMu]
    rw [this]
    exact (TensorProduct.lid A M).injective.comp h2
  tfae_have 2 → 3 := fun h I _ => h I
  tfae_have 3 → 1 := fun h =>
    Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr fun I hI => h I hI
  tfae_finish

 

@[book "prop:flt-dedekind"]
theorem flt_dedekind (A : Type u) (M : Type v) [CommRing A] [IsDedekindDomain A] [AddCommGroup M]
    [Module A M] :
    Module.Flat A M ↔ ∀ x : M, (∃ a : A, a ≠ 0 ∧ a • x = 0) → x = 0 := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  refine forall_congr' fun x => ?_
  rw [Submodule.mem_bot, Submodule.mem_torsion_iff]
  refine imp_congr_left ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, nonZeroDivisors.ne_zero a.2, ha⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h⟩

 

 

@[book "def:flt-trivial-relation"]
abbrev FltTrivialRelation {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (a : Fin n → A) (x : Fin n → M) : Prop :=
  Module.IsTrivialRelation a x

 
theorem flt_trivial_relation_sum {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} {a : Fin n → A} {x : Fin n → M} (h : FltTrivialRelation a x) :
    ∑ i, a i • x i = 0 :=
  Module.sum_smul_eq_zero_of_isTrivialRelation h

private theorem flt_matrix_relations
    {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → M), ∑ i, a i • x i = 0 → FltTrivialRelation a x)
    {n : ℕ} : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin n) A) (x : Fin n → M),
      (∀ k, ∑ i, P k i • x i = 0) →
      ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) A) (y : Fin q → M),
        (∀ i, x i = ∑ j, B i j • y j) ∧ P * B = 0 := by
  intro m
  induction m with
  | zero =>
    intro P x _
    refine ⟨n, 1, x, fun i => ?_, ?_⟩
    · simp [Matrix.one_apply]
    · ext k
      exact k.elim0
  | succ m ih =>
    intro P x hx
    obtain ⟨q, B, y, hy, hB⟩ := ih (fun k => P k.castSucc) x (fun k => hx k.castSucc)
    have h1 : ∑ j, (∑ i, P (Fin.last m) i * B i j) • y j = 0 := by
      rw [← hx (Fin.last m)]
      simp_rw [Finset.sum_smul, hy, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    obtain ⟨r, C, z, hz, hC⟩ := h q _ y h1
    refine ⟨r, B * Matrix.of C, z, fun i => ?_, ?_⟩
    · rw [hy i]
      simp_rw [Matrix.mul_apply, Finset.sum_smul, hz, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    · rw [← Matrix.mul_assoc]
      ext k j
      refine Fin.lastCases ?_ (fun k => ?_) k
      · exact hC j
      · have h2 : ∀ l, (P * B) k.castSucc l = 0 := fun l => congrFun (congrFun hB k) l
        rw [Matrix.mul_apply]
        simp [h2]

 

@[book "thm:flt-equational"]
theorem flt_equational (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → M), ∑ i, a i • x i = 0 → FltTrivialRelation a x,
      ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) A) (x : Fin n → M),
        (∀ k, ∑ i, P k i • x i = 0) →
        ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) A) (y : Fin q → M),
          (∀ i, x i = ∑ j, B i j • y j) ∧ P * B = 0] := by
  tfae_have 1 → 2 := fun h n a x hx => Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx
  tfae_have 2 → 3 := fun h m n P x hx => flt_matrix_relations h m P x hx
  tfae_have 3 → 1 := by
    intro h
    refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hf => ?_
    obtain ⟨q, B, y, hy, hB⟩ := h 1 l (fun _ => f) x (fun _ => hf)
    exact ⟨q, B, y, hy, fun j => congrFun (congrFun hB 0) j⟩
  tfae_finish

 

@[book "prop:flt-limits"]
theorem flt_limits (A : Type u) [CommRing A] :
    (∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [DecidableEq ι] (G : ι → Type v)
      [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (f : ∀ i j, i ≤ j → G i →ₗ[A] G j)
      [DirectedSystem G fun i j h => f i j h],
      (∀ i, Module.Flat A (G i)) → Module.Flat A (Module.DirectLimit G f)) ∧
    ∀ (M : Type v) [AddCommGroup M] [Module A M] (S : Submonoid A), Module.Flat A M →
      Module.Flat A (LocalizedModule S M) ∧
        Module.Flat (Localization S) (LocalizedModule S M) := by
  constructor
  · intro ι _ _ _ _ G _ _ f _ hG
    refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hx => ?_
    have h1 : ∀ i : Fin l, ∃ (j : ι) (y : G j), Module.DirectLimit.of A ι G f j y = x i :=
      fun i => Module.DirectLimit.exists_of (x i)
    choose j y hy using h1
    obtain ⟨k, hk⟩ := Finite.exists_le j
    have h2 : Module.DirectLimit.of A ι G f k (∑ i, a i • f (j i) k (hk i) (y i)) = 0 := by
      rw [map_sum, ← hx]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Module.DirectLimit.of_f, hy]
    obtain ⟨m, hkm, hm⟩ := Module.DirectLimit.of.zero_exact h2
    have h3 : ∑ i, a i • f k m hkm (f (j i) k (hk i) (y i)) = 0 := by
      rw [← hm, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have _ := hG m
    obtain ⟨q, b, z, hz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h3
    refine ⟨q, b, fun s => Module.DirectLimit.of A ι G f m (z s), fun i => ?_, hb⟩
    rw [← hy i, ← Module.DirectLimit.of_f (hij := hk i), ← Module.DirectLimit.of_f (hij := hkm)]
    refine (congrArg (Module.DirectLimit.of A ι G f m) (hz i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]
  · intro M _ _ S hM
    have h1 : Module.Flat (Localization S) (LocalizedModule S M) := inferInstance
    exact ⟨(Module.flat_iff_of_isLocalization (Localization S) S _).mp h1, h1⟩

 

 

@[book "prop:flt-local"]
theorem flt_local (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ (p : Ideal A) [p.IsPrime],
        Module.Flat (Localization.AtPrime p) (LocalizedModule p.primeCompl M),
      ∀ (m : Ideal A) [m.IsMaximal],
        Module.Flat (Localization.AtPrime m) (LocalizedModule m.primeCompl M)] := by
  tfae_have 1 → 2 := fun h p _ => inferInstance
  tfae_have 2 → 3 := fun h m _ => h m
  tfae_have 3 → 1 := by
    intro h
    refine Module.flat_of_localized_maximal M fun m _ => ?_
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime m) m.primeCompl _).mp
      (h m)
  tfae_finish

private theorem flt_exists_basis
    {A : Type u} {M : Type v} [CommRing A] [IsLocalRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Flat A M] {ι : Type w} [Finite ι] (x : ι → M)
    (hx : Submodule.span A (Set.range x) = ⊤) :
    ∃ (r : ℕ) (a : Fin r → ι) (b : Module.Basis (Fin r) A M), ∀ i, b i = x (a i) := by
  have _ : Module.Free A M := Module.free_of_flat_of_isLocalRing
  have _ : Module.FinitePresentation A M := Module.finitePresentation_of_projective A M
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat
    (fun i : ULift.{u} (Fin n) => x (e.symm i.down)) (by
      rw [← hx]
      congr 1
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨e i⟩, by simp⟩)
  have _ : Finite κ := Module.Finite.finite_basis b
  obtain ⟨r, ⟨g⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨r, fun i => e.symm (a (g.symm i)).down, b.reindex g, fun i => by
    rw [Module.Basis.reindex_apply, hb]⟩

 

@[book "thm:flt-local-free"]
theorem flt_local_free (A : Type u) (M : Type v) [CommRing A] [IsLocalRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Flat A M] :
    Module.Free A M ∧
    ∀ s : Set M, Submodule.span A s = ⊤ → (∀ t : Set M, t ⊂ s → Submodule.span A t ≠ ⊤) →
      LinearIndependent A ((↑) : s → M) := by
  refine ⟨Module.free_of_flat_of_isLocalRing, fun s hs hmin => ?_⟩
  obtain ⟨t, hts, htf, ht⟩ : ∃ t : Set M, t ⊆ s ∧ t.Finite ∧ Submodule.span A t = ⊤ := by
    have h1 : (Submodule.span A s).FG := hs ▸ Module.Finite.fg_top
    obtain ⟨t, h2, h3⟩ := Submodule.fg_span_iff_fg_span_finset_subset s |>.mp h1
    exact ⟨t, h2, t.finite_toSet, by rw [← h3, hs]⟩
  have hst : t = s := by
    by_contra h
    exact hmin t (hts.ssubset_of_ne h) ht
  subst hst
  have _ : Finite t := htf
  obtain ⟨r, a, b, hb⟩ := flt_exists_basis (A := A) ((↑) : t → M) (by rw [Subtype.range_coe, ht])
  have h1 : Set.range b = t := by
    by_contra h
    refine hmin (Set.range b) (LE.le.ssubset_of_ne ?_ h) b.span_eq
    rintro _ ⟨i, rfl⟩
    rw [hb]
    exact (a i).2
  have h2 := b.linearIndependent.linearIndepOn_id
  rw [h1] at h2
  exact h2

 

@[book "def:flt-locally-free"]
def FltLocallyFree (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

 
@[book "def:flt-locally-free"]
def FltLocallyFreeRank (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    Nonempty (LocalizedModule p.primeCompl M ≃ₗ[Localization.AtPrime p]
      (Fin r → Localization.AtPrime p))

 

def fltMinors (A : Type u) {M : Type v} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → M) (e : ℕ) : Ideal A :=
  Ideal.span {d | ∃ (u : Fin e → Fin n → A) (c : Fin e → Fin n),
    (∀ i, ∑ k, u i k • x k = 0) ∧ d = Matrix.det (Matrix.of fun i l => u i (c l))}

 

def fltFitting (A : Type u) {M : Type v} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → M) (j : ℤ) : Ideal A :=
  fltMinors A x ((n : ℤ) - j).toNat

 
theorem flt_fitting_neg_one {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) : fltFitting A x (-1 : ℤ) = ⊥ := by
  have h1 : ((n : ℤ) - (-1)).toNat = n + 1 := by omega
  rw [fltFitting, h1, fltMinors, Ideal.span_eq_bot]
  rintro d ⟨u, c, -, rfl⟩
  obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  exact Matrix.det_zero_of_column_eq hij fun k => by simp [hc]

private theorem flt_minors_zero {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) : fltMinors A x 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩)

 
theorem flt_split {n r s : ℕ} (hn : r + s = n) (c : Fin s → Fin n) (hc : Function.Injective c) :
    ∃ e : Fin r ⊕ Fin s ≃ Fin n, ∀ l, e (Sum.inr l) = c l := by
  classical
  have h1 : Fintype.card {k // k ∉ Set.range c} = r := by
    have h2 := Fintype.card_subtype_compl (fun k => k ∈ Set.range c)
    have h3 : Fintype.card {k // k ∈ Set.range c} = s := by
      refine (Fintype.card_congr (Equiv.ofInjective c hc)).symm.trans ?_
      exact Fintype.card_fin s
    rw [h3, Fintype.card_fin] at h2
    rw [h2]
    omega
  let f : Fin r ≃ {k // k ∉ Set.range c} := (Fintype.equivFinOfCardEq h1).symm
  refine ⟨((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective c hc) f)).trans
    (Equiv.sumCompl fun k => k ∈ Set.range c), fun l => ?_⟩
  simp

private theorem flt_minors_of_basis
    {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N] [Module R N]
    {n r s : ℕ} (x : Fin n → N) (e : Fin s ⊕ Fin r ≃ Fin n) (b : Module.Basis (Fin r) R N)
    (hb : ∀ i, b i = x (e (Sum.inr i))) :
    fltMinors R x s = ⊤ ∧ fltMinors R x (s + 1) = ⊥ := by
  let g : Fin s → Fin r → R := fun l i => b.repr (x (e (Sum.inl l))) i
  have hg : ∀ l, x (e (Sum.inl l)) = ∑ i, g l i • x (e (Sum.inr i)) := by
    intro l
    simp_rw [← hb]
    exact (b.sum_repr _).symm
  let U : Fin s → Fin n → R := fun l k =>
    Sum.elim (fun l' => if l = l' then 1 else 0) (fun i => -g l i) (e.symm k)
  have hUl : ∀ l l', U l (e (Sum.inl l')) = if l = l' then 1 else 0 := by
    intro l l'
    simp [U]
  have hUr : ∀ l i, U l (e (Sum.inr i)) = -g l i := by
    intro l i
    simp [U]
  constructor
  · rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨U, fun l => e (Sum.inl l), fun l => ?_, ?_⟩
    · rw [← e.sum_comp, Fintype.sum_sum_type]
      simp_rw [hUl, hUr]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        neg_smul, Finset.sum_neg_distrib]
      rw [← hg l, add_neg_cancel]
    · have h1 : (Matrix.of fun i l => U i (e (Sum.inl l))) = 1 := by
        ext i l
        rw [Matrix.of_apply, hUl, Matrix.one_apply]
      rw [h1, Matrix.det_one]
  · rw [fltMinors, Ideal.span_eq_bot]
    rintro d ⟨V, c, hV, rfl⟩
    have h1 : ∀ m k, V m k = ∑ l, V m (e (Sum.inl l)) * U l k := by
      intro m k
      have h2 := hV m
      rw [← e.sum_comp, Fintype.sum_sum_type] at h2
      simp_rw [hg, Finset.smul_sum, smul_smul] at h2
      rw [Finset.sum_comm, ← Finset.sum_add_distrib] at h2
      simp_rw [← Finset.sum_smul, ← add_smul, ← hb] at h2
      have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h2
      obtain ⟨t, rfl⟩ := e.surjective k
      rcases t with l' | i
      · simp_rw [hUl]
        simp
      · simp_rw [hUr, mul_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right (h3 i)
    let V' : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
      Matrix.of fun m => Fin.snoc (fun l => V m (e (Sum.inl l))) 0
    let U' : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
      Matrix.of (Fin.snoc (fun l j => U l (c j)) 0)
    have h4 : (Matrix.of fun i l => V i (c l)) = V' * U' := by
      ext i j
      rw [Matrix.of_apply, h1, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [V', U']
    rw [h4, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (Fin.last s), zero_mul]
    intro i
    simp [V']

 

private theorem flt_span_of_minors {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N]
    [Module R N] {n r s : ℕ} (x : Fin n → N) (hx : Submodule.span R (Set.range x) = ⊤)
    (e : Fin r ⊕ Fin s ≃ Fin n) (u : Fin s → Fin n → R) (c : Fin s → Fin n)
    (he : ∀ l, e (Sum.inr l) = c l) (hu : ∀ i, ∑ k, u i k • x k = 0)
    (hd : IsUnit (Matrix.det (Matrix.of fun i l => u i (c l)))) :
    ⊤ ≤ Submodule.span R (Set.range fun i => x (e (Sum.inl i))) := by
  classical
  rw [← hx, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨t, rfl⟩ := e.surjective k
  rcases t with i | l
  · exact Submodule.subset_span ⟨i, rfl⟩
  · let W : Matrix (Fin s) (Fin s) R := Matrix.of fun i l => u i (c l)
    have h3 : ∀ i, ∑ l, W i l • x (c l) ∈
        Submodule.span R (Set.range fun i => x (e (Sum.inl i))) := by
      intro i
      have h4 := hu i
      rw [← e.sum_comp, Fintype.sum_sum_type] at h4
      simp_rw [he] at h4
      change ∑ l, u i (c l) • x (c l) ∈ _
      rw [eq_neg_of_add_eq_zero_right h4]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have h5 : x (c l) = ∑ i, W⁻¹ l i • ∑ l', W i l' • x (c l') := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul W hd,
        Matrix.one_apply]
      simp
    change x (e (Sum.inr l)) ∈ _
    rw [he, h5]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h3 i)

 
private theorem flt_unit_minor {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n s : ℕ} (x : Fin n → N) (h1 : fltMinors R x s = ⊤) :
    ∃ (u : Fin s → Fin n → R) (c : Fin s → Fin n), Function.Injective c ∧
      (∀ i, ∑ k, u i k • x k = 0) ∧ IsUnit (Matrix.det (Matrix.of fun i l => u i (c l))) := by
  obtain ⟨u, c, hu, hd⟩ : ∃ (u : Fin s → Fin n → R) (c : Fin s → Fin n),
      (∀ i, ∑ k, u i k • x k = 0) ∧ IsUnit (Matrix.det (Matrix.of fun i l => u i (c l))) := by
    by_contra h
    push Not at h
    refine (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h1 ▸ ?_))
    refine Ideal.span_le.mpr ?_
    rintro d ⟨u, c, hu, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (h u c hu)
  refine ⟨u, c, fun i j hij => ?_, hu, hd⟩
  by_contra hne
  rw [Matrix.det_zero_of_column_eq hne fun k => by simp [hij]] at hd
  exact not_isUnit_zero hd

private theorem flt_basis_of_minors {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n r s : ℕ} (hn : r + s = n) (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) (h1 : fltMinors R x s = ⊤)
    (h2 : fltMinors R x (s + 1) = ⊥) : Nonempty (N ≃ₗ[R] (Fin r → R)) := by
  classical
  obtain ⟨u, c, hc, hu, hd⟩ := flt_unit_minor x h1
  obtain ⟨e, he⟩ := flt_split hn c hc
  have hli : LinearIndependent R fun i => x (e (Sum.inl i)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i0 => ?_
    let v : Fin n → R := fun k => Sum.elim g (fun _ => 0) (e.symm k)
    have hv : ∑ k, v k • x k = 0 := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simpa [v] using hg
    let u' : Fin (s + 1) → Fin n → R := Fin.snoc u v
    let c' : Fin (s + 1) → Fin n := Fin.snoc c (e (Sum.inl i0))
    have h3 : Matrix.det (Matrix.of fun i l => u' i (c' l)) = 0 := by
      have h4 : Matrix.det (Matrix.of fun i l => u' i (c' l)) ∈ fltMinors R x (s + 1) := by
        refine Ideal.subset_span ⟨u', c', fun i => ?_, rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa [u'] using hv
        · simpa [u'] using hu i
      rw [h2] at h4
      exact h4
    rw [Matrix.det_succ_row _ (Fin.last s), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
      at h3
    · have h5 : (Matrix.of fun i l => u' i (c' l)).submatrix (Fin.last s).succAbove
          (Fin.last s).succAbove = Matrix.of fun i l => u i (c l) := by
        ext i l
        simp [u', c']
      rw [h5, hd.mul_left_eq_zero] at h3
      have h6 : IsUnit ((-1 : R) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ))) :=
        (isUnit_one.neg).pow _
      rw [h6.mul_right_eq_zero] at h3
      simpa [u', c', v] using h3
    · intro l _
      have h7 : v (c l) = 0 := by
        rw [← he l]
        simp [v]
      simp [u', c', h7]
  exact ⟨(Module.Basis.mk hli (flt_span_of_minors x hx e u c he hu hd)).equivFun⟩

private theorem flt_local_fitting {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n : ℕ} (r : ℕ) (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) :
    Nonempty (N ≃ₗ[R] (Fin r → R)) ↔
      fltFitting R x (r : ℤ) = ⊤ ∧ fltFitting R x ((r : ℤ) - 1) = ⊥ := by
  constructor
  · rintro ⟨f⟩
    have _ : Module.Free R N := Module.Free.of_equiv f.symm
    have _ : Module.Finite R N := Module.Finite.equiv f.symm
    obtain ⟨r', a, b, hb⟩ := flt_exists_basis x hx
    obtain rfl : r = r' := by
      simpa using Fintype.card_congr
        ((Module.Basis.ofEquivFun f).indexEquiv b)
    have ha : Function.Injective a := by
      intro i j hij
      exact b.injective (by rw [hb, hb, hij])
    have hr : r ≤ n := by simpa using Fintype.card_le_of_injective a ha
    obtain ⟨e, he⟩ := flt_split (r := n - r) (by omega) a ha
    have h1 := flt_minors_of_basis x e b fun i => by rw [he, hb]
    have h2 : ((n : ℤ) - r).toNat = n - r := by omega
    have h3 : ((n : ℤ) - (r - 1)).toNat = n - r + 1 := by omega
    rwa [fltFitting, fltFitting, h2, h3]
  · rintro ⟨h1, h2⟩
    have hr : r ≤ n := by
      by_contra h
      have h3 : ((n : ℤ) - (r - 1)).toNat = 0 := by omega
      rw [fltFitting, h3, flt_minors_zero] at h2
      exact top_ne_bot h2
    have h2' : ((n : ℤ) - r).toNat = n - r := by omega
    have h3 : ((n : ℤ) - (r - 1)).toNat = n - r + 1 := by omega
    rw [fltFitting, h2'] at h1
    rw [fltFitting, h3] at h2
    exact flt_basis_of_minors (by omega) x hx h1 h2

private theorem flt_minors_map {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (e : ℕ) (S : Submonoid A) :
    fltMinors (Localization S) (fun i => LocalizedModule.mkLinearMap S M (x i)) e =
      (fltMinors A x e).map (algebraMap A (Localization S)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro d ⟨u, c, hu, rfl⟩
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite S
      (fun p : Fin e × Fin n => u p.1 p.2)
    choose w hw using ht
    have h1 : ∀ i, ∃ s : S, (s : A) • ∑ k, w (i, k) • x k = 0 := by
      intro i
      have h2 : LocalizedModule.mkLinearMap S M (∑ k, w (i, k) • x k) = 0 := by
        rw [map_sum]
        have h3 : ∀ k, LocalizedModule.mkLinearMap S M (w (i, k) • x k) =
            (t : A) • (u i k • LocalizedModule.mkLinearMap S M (x k)) := by
          intro k
          rw [map_smul, ← algebraMap_smul (Localization S) (w (i, k)), hw (i, k), smul_assoc]
        simp_rw [h3, ← Finset.smul_sum, hu i, smul_zero]
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)).mp h2
      exact ⟨s, hs⟩
    choose s hs using h1
    let W : Matrix (Fin e) (Fin e) A := Matrix.of fun i l => (s i : A) * w (i, c l)
    have h4 : W.det ∈ fltMinors A x e := by
      refine Ideal.subset_span ⟨fun i k => (s i : A) * w (i, k), c, fun i => ?_, rfl⟩
      simp_rw [mul_smul, ← Finset.smul_sum]
      exact hs i
    have h5 := Ideal.mem_map_of_mem (algebraMap A (Localization S)) h4
    have h6 : algebraMap A (Localization S) W.det =
        (∏ i, algebraMap A (Localization S) ((s i : A) * t)) *
          Matrix.det (Matrix.of fun i l => u i (c l)) := by
      rw [RingHom.map_det, ← Matrix.det_mul_column]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, W, map_mul, hw]
      rw [Algebra.smul_def, mul_assoc]
    rw [h6] at h5
    refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp h5
    refine IsUnit.prod_univ_iff.mpr fun i => ?_
    exact IsLocalization.map_units (Localization S) (s i * t)
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro d ⟨u, c, hu, rfl⟩
    refine Ideal.subset_span ⟨fun i k => algebraMap A _ (u i k), c, fun i => ?_, ?_⟩
    · simp_rw [algebraMap_smul, ← map_smul, ← map_sum, hu i, map_zero]
    · rw [RingHom.map_det]
      rfl

 

@[book "prop:flt-projective"]
theorem flt_projective (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    (Module.FinitePresentation A M →
      List.TFAE [Module.Flat A M, Module.Projective A M, FltLocallyFree A M]) ∧
    ∀ (n : ℕ) (x : Fin n → M), Submodule.span A (Set.range x) = ⊤ → ∀ r : ℕ,
      (FltLocallyFreeRank A M r ↔
        fltFitting A x (r : ℤ) = ⊤ ∧ fltFitting A x ((r : ℤ) - 1) = ⊥) := by
  constructor
  · intro _
    tfae_have 1 → 2 := fun _ => Module.Flat.projective_of_finitePresentation
    tfae_have 2 → 3 := by
      intro _ p _
      have _ : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
        inferInstance
      exact Module.free_of_flat_of_isLocalRing
    tfae_have 3 → 1 := by
      intro h
      have h1 := (flt_local A M).out 1 2
      refine h1.mpr fun p _ => ?_
      have _ := h p
      infer_instance
    tfae_finish
  · intro n x hx r
    have key : ∀ (p : Ideal A) [p.IsPrime],
        Nonempty (LocalizedModule p.primeCompl M ≃ₗ[Localization.AtPrime p]
          (Fin r → Localization.AtPrime p)) ↔
        (fltFitting A x (r : ℤ)).map (algebraMap A (Localization.AtPrime p)) = ⊤ ∧
          (fltFitting A x ((r : ℤ) - 1)).map (algebraMap A (Localization.AtPrime p)) = ⊥ := by
      intro p _
      have h1 := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl M) hx
      rw [← Set.range_comp] at h1
      refine (flt_local_fitting r _ h1).trans ?_
      rw [fltFitting, fltFitting, fltFitting, fltFitting]
      exact Iff.of_eq (congrArg₂ (fun I J => I = ⊤ ∧ J = ⊥) (flt_minors_map x _ _)
        (flt_minors_map x _ _))
    constructor
    · intro h
      constructor
      · refine Ideal.eq_of_localization_maximal fun p hp => ?_
        rw [((key p).mp (h p)).1, Ideal.map_top]
      · refine Ideal.eq_of_localization_maximal fun p hp => ?_
        rw [((key p).mp (h p)).2, Ideal.map_bot]
    · rintro ⟨h1, h2⟩ p _
      refine (key p).mpr ?_
      rw [h1, h2, Ideal.map_top, Ideal.map_bot]
      exact ⟨rfl, rfl⟩

 

private theorem flt_generators_local {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n : ℕ} (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) (j : ℕ) :
    (∃ y : Fin j → N, Submodule.span R (Set.range y) = ⊤) ↔ fltFitting R x (j : ℤ) = ⊤ := by
  classical
  have hj : ((n : ℤ) - j).toNat = n - j := by omega
  rw [fltFitting, hj]
  constructor
  · rintro ⟨y, hy⟩
    have _ : Module.Finite R N := ⟨⟨Finset.univ.image x, by simpa using hx⟩⟩
    let k := IsLocalRing.ResidueField R
    have hspan : ∀ {ι : Type} (z : ι → N), Submodule.span R (Set.range z) = ⊤ →
        Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[R] z i) = ⊤ := by
      intro ι z hz
      have h1 := Submodule.baseChange_span (R := R) (A := k) (Set.range z)
      rw [hz, Submodule.baseChange_top, ← Set.range_comp] at h1
      exact h1.symm
    obtain ⟨κ, a, ha, hspa, hli⟩ :=
      exists_linearIndependent' k fun i => (1 : k) ⊗ₜ[R] x i
    have _ : Finite κ := Finite.of_injective a ha
    have _ : Fintype κ := Fintype.ofFinite κ
    rw [hspan x hx] at hspa
    let b := Module.Basis.mk hli hspa.ge
    have hcard : Fintype.card κ ≤ j := by
      have h1 := finrank_range_le_card (R := k) fun i => (1 : k) ⊗ₜ[R] y i
      rw [Set.finrank, hspan y hy, finrank_top, Module.finrank_eq_card_basis b,
        Fintype.card_fin] at h1
      exact h1
    have hgen := IsLocalRing.span_eq_top_of_tmul_eq_basis (x ∘ a) b fun i => by
      rw [Module.Basis.mk_apply]
      rfl
    have hT : n - j ≤ Fintype.card {i // i ∉ Set.range a} := by
      have h1 := Fintype.card_subtype_compl fun i => i ∈ Set.range a
      have h2 : Fintype.card {i // i ∈ Set.range a} = Fintype.card κ :=
        (Fintype.card_congr (Equiv.ofInjective a ha)).symm
      rw [h2, Fintype.card_fin] at h1
      rw [h1]
      omega
    obtain ⟨c⟩ : Nonempty (Fin (n - j) ↪ {i // i ∉ Set.range a}) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    have hg : ∀ l, ∃ g : κ → R, ∑ i, g i • x (a i) = x (c l) := fun l =>
      (Submodule.mem_span_range_iff_exists_fun R).mp (hgen ▸ Submodule.mem_top)
    choose g hg using hg
    rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨fun l => Pi.single (c l).1 1 - ∑ i, g l i • Pi.single (a i) 1,
      fun l => (c l).1, fun l => ?_, ?_⟩
    · have h1 : Fintype.linearCombination R x
          (Pi.single (c l).1 1 - ∑ i, g l i • Pi.single (a i) 1) = 0 := by
        rw [map_sub, map_sum]
        simp only [map_smul, Fintype.linearCombination_apply_single, one_smul]
        rw [hg, sub_self]
      exact h1
    · have h1 : (Matrix.of fun i l => (Pi.single (c i).1 (1 : R) -
          ∑ k, g i k • Pi.single (a k) (1 : R) : Fin n → R) (c l).1) = 1 := by
        ext i l
        have h2 : ∑ k, (g i k • Pi.single (a k) (1 : R) : Fin n → R) (c l).1 = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have h3 : (c l).1 ≠ a k := fun h => (c l).2 ⟨k, h.symm⟩
            rw [Pi.smul_apply, Pi.single_eq_of_ne h3, smul_zero]
        rw [Matrix.of_apply, Pi.sub_apply, Finset.sum_apply, h2, sub_zero]
        simp [Matrix.one_apply, Pi.single_apply, Subtype.ext_iff.symm, eq_comm]
      rw [h1, Matrix.det_one]
  · intro h
    obtain ⟨u, c, hc, hu, hd⟩ := flt_unit_minor x h
    have hn : n - (n - j) + (n - j) = n := by omega
    obtain ⟨e, he⟩ := flt_split hn c hc
    have h1 := flt_span_of_minors x hx e u c he hu hd
    have h2 : n - (n - j) ≤ j := by omega
    refine ⟨fun i => if h : i.1 < n - (n - j) then x (e (Sum.inl ⟨i, h⟩)) else 0,
      top_le_iff.mp (h1.trans (Submodule.span_mono ?_))⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le h2⟩, dite_eq_left i.2⟩

 

@[book "prop:lclz-fitting-generators"]
theorem flt_fitting_generators (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (hx : Submodule.span A (Set.range x) = ⊤) (p : Ideal A) [p.IsPrime]
    (j : ℕ) :
    (∃ y : Fin j → LocalizedModule p.primeCompl M,
      Submodule.span (Localization.AtPrime p) (Set.range y) = ⊤) ↔
        ¬ fltFitting A x (j : ℤ) ≤ p := by
  have h1 := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M) hx
  rw [← Set.range_comp] at h1
  refine (flt_generators_local _ h1 j).trans ?_
  have h2 : fltFitting (Localization.AtPrime p)
      (LocalizedModule.mkLinearMap p.primeCompl M ∘ x) (j : ℤ) =
        (fltFitting A x (j : ℤ)).map (algebraMap A (Localization.AtPrime p)) :=
    flt_minors_map x _ _
  rw [h2, ← not_iff_not, not_not, ← ne_eq,
    IsLocalization.map_algebraMap_ne_top_iff_disjoint p.primeCompl]
  constructor
  · intro h a ha
    by_contra hp
    exact Set.disjoint_left.mp h hp ha
  · exact fun h => Set.disjoint_left.mpr fun a ha hI => ha (h hI)

 

 

@[book "prop:flt-base-change"]
theorem flt_base_change (A : Type u) (B : Type v) [CommRing A] [CommRing B] :
    (∀ [Algebra A B],
      (∀ (M : Type w) [AddCommGroup M] [Module A M], Module.Flat A M →
        Module.Flat B (TensorProduct A B M)) ∧
      (∀ (C : Type w) [CommRing C] [Algebra A C], FltFlatHom (algebraMap A C) →
        FltFlatHom (algebraMap B (TensorProduct A B C))) ∧
      ∀ (X : Type w) [AddCommGroup X] [Module A X] [Module B X] [IsScalarTower A B X],
        FltFlatHom (algebraMap A B) → Module.Flat B X → Module.Flat A X) ∧
    (∀ (C : Type w) [CommRing C] (φ : A →+* B) (ψ : B →+* C),
      FltFlatHom φ → FltFlatHom ψ → FltFlatHom (ψ.comp φ)) ∧
    ∀ (φ : A →+* B) (q : Ideal B) [q.IsPrime], FltFlatHom φ →
      FltFlatHom (Localization.localRingHom (q.comap φ) q φ rfl) := by
  refine ⟨fun {_} => ⟨fun M _ _ _ => inferInstance, fun C _ _ h => ?_, fun X _ _ _ _ h _ => ?_⟩,
    fun C _ φ ψ h1 h2 => h1.comp h2, fun φ q _ h => h.localRingHom q _ rfl⟩
  · have _ : Module.Flat A C := RingHom.flat_algebraMap_iff.mp h
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · have _ : Module.Flat A B := RingHom.flat_algebraMap_iff.mp h
    exact Module.Flat.trans A B X

 

@[book "def:flt-faithfully-flat"]
abbrev FltFaithfullyFlat (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    Prop :=
  Module.FaithfullyFlat A M

 

@[book "def:flt-faithfully-flat"]
abbrev FltFaithfullyFlatHom {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B) :
    Prop :=
  φ.FaithfullyFlat

 

theorem flt_faithfully_flat_iff (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M]
    [Module A M] :
    FltFaithfullyFlat A M ↔ Module.Flat A M ∧
      ∀ (N : Type max u v) [AddCommGroup N] [Module A N],
        Nontrivial N → Nontrivial (TensorProduct A N M) :=
  Module.FaithfullyFlat.iff_flat_and_rTensor_faithful A M

 

@[book "prop:flt-faithful-module"]
theorem flt_faithful_module (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Flat A M] :
    List.TFAE [FltFaithfullyFlat A M,
      ∀ (m : Ideal A) [m.IsMaximal], m • (⊤ : Submodule A M) ≠ ⊤,
      ∀ (N' N N'' : Type max u v) [AddCommGroup N'] [AddCommGroup N] [AddCommGroup N'']
        [Module A N'] [Module A N] [Module A N''] (f : N' →ₗ[A] N) (g : N →ₗ[A] N''),
        Function.Exact (f.rTensor M) (g.rTensor M) → Function.Exact f g] := by
  tfae_have 1 → 2 := fun h m hm =>
    ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A M).mp h).2 m hm.ne_top
  tfae_have 2 → 1 := fun h => ⟨fun {m} hm => h m⟩
  tfae_have 1 → 3 := fun h N' N N'' _ _ _ _ _ _ f g hfg =>
    Module.FaithfullyFlat.rTensor_reflects_exact A M f g hfg
  tfae_have 3 → 1 := fun h =>
    (Module.FaithfullyFlat.iff_exact_iff_rTensor_exact A M).mpr fun f g =>
      ⟨fun hfg => Module.Flat.rTensor_exact M hfg, h _ _ _ f g⟩
  tfae_finish

 

@[book "thm:flt-faithful"]
theorem flt_faithful {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : FltFlatHom φ) :
    List.TFAE [FltFaithfullyFlatHom φ,
      ∀ (m : Ideal A) [m.IsMaximal], m.map φ ≠ ⊤,
      Function.Surjective (PrimeSpectrum.comap φ)] := by
  tfae_have 1 ↔ 3 := by
    rw [FltFaithfullyFlatHom, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    exact and_iff_right hφ
  tfae_have 3 → 2 := by
    intro h m hm
    obtain ⟨q, hq⟩ := h ⟨m, hm.isPrime⟩
    refine ne_top_of_le_ne_top q.2.ne_top (Ideal.map_le_iff_le_comap.mpr ?_)
    exact (congrArg PrimeSpectrum.asIdeal hq).ge
  tfae_have 2 → 1 := by
    intro h
    let _ := φ.toAlgebra
    have _ : Module.Flat A B := hφ
    have h5 : ∀ (m : Ideal A) [m.IsMaximal], m • (⊤ : Submodule A B) ≠ ⊤ := by
      intro m _ hm
      rw [Ideal.smul_top_eq_map] at hm
      exact h m ((Submodule.restrictScalars_eq_top_iff A B B).mp hm)
    exact ((flt_faithful_module A B).out 1 2).mpr h5
  tfae_finish

 

@[book "cor:flt-local-faithful"]
theorem flt_local_faithful {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : FltFlatHom φ) :
    FltFaithfullyFlatHom φ ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  have h1 : FltFaithfullyFlatHom φ := by
    refine ((flt_faithful φ hφ).out 1 2).mpr fun m _ => ?_
    rw [IsLocalRing.eq_maximalIdeal ‹m.IsMaximal›]
    have h2 := ((IsLocalRing.local_hom_tfae φ).out 1 3).mp ‹IsLocalHom φ›
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top h2
  exact ⟨h1, ((flt_faithful φ hφ).out 1 3).mp h1⟩

 

 

@[book "thm:flt-going-down"]
theorem flt_going_down {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : FltFlatHom φ) :
    (∀ (p' p : PrimeSpectrum A) (q : PrimeSpectrum B), p' ≤ p → PrimeSpectrum.comap φ q = p →
      ∃ q' ≤ q, PrimeSpectrum.comap φ q' = p') ∧
    ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum A), Monotone p → ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap φ q = p (Fin.last n) →
      ∃ Q : Fin (n + 1) → PrimeSpectrum B, Monotone Q ∧ Q (Fin.last n) = q ∧
        ∀ i, PrimeSpectrum.comap φ (Q i) = p i := by
  have key : ∀ (p' p : PrimeSpectrum A) (q : PrimeSpectrum B), p' ≤ p →
      PrimeSpectrum.comap φ q = p → ∃ q' ≤ q, PrimeSpectrum.comap φ q' = p' := by
    intro p' p q hp hq
    let _ := φ.toAlgebra
    have _ : Module.Flat A B := hφ
    have _ : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    obtain ⟨Q, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := A) (p := p'.asIdeal)
      (q := p.asIdeal) q.asIdeal hp
    exact ⟨⟨Q, h2⟩, h1, PrimeSpectrum.ext h3.over.symm⟩
  refine ⟨key, fun n => ?_⟩
  induction n with
  | zero =>
    intro p _ q hq
    refine ⟨fun _ => q, monotone_const, rfl, fun i => ?_⟩
    rw [hq]
    exact congrArg p (Fin.ext (by have := i.2; simp only [Fin.val_last]; omega))
  | succ n ih =>
    intro p hp q hq
    obtain ⟨q', h1, h2⟩ := key (p (Fin.last n).castSucc) _ q (hp (Fin.le_last _)) hq
    obtain ⟨Q, h3, h4, h5⟩ := ih (fun i => p i.castSucc)
      (fun i j hij => hp (Fin.castSucc_le_castSucc_iff.mpr hij)) q' h2
    refine ⟨Fin.snoc Q q, ?_, by simp, fun i => ?_⟩
    · have h6 : ∀ i, Q i ≤ q := fun i => (h3 (Fin.le_last i)).trans (h4.le.trans h1)
      intro i j
      refine Fin.lastCases (fun _ => ?_) (fun j => ?_) j
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simpa using h6 i
      · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
        · exact absurd h (not_le_of_gt (Fin.castSucc_lt_last j))
        · simpa using h3 (Fin.castSucc_le_castSucc_iff.mp h)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hq
      · simpa using h5 i

 

@[book "prop:flt-dimension-formula"]
theorem flt_dimension_formula (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    (Algebra.HasGoingDown A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))) ∧
    (Module.Flat A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))) := by
  have key : Algebra.HasGoingDown A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
    intro _
    let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
    have h0 : IsLocalHom (algebraMap A B) ↔ I ≤ IsLocalRing.maximalIdeal B :=
      (IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 3
    have hI : I ≤ IsLocalRing.maximalIdeal B := h0.mp inferInstance
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
    have _ : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI)
    have _ : IsLocalRing (B ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have h2 : (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal (B ⧸ I) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    change ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ I)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← h2, h1]
    rfl
  exact ⟨key, fun _ => key inferInstance⟩

 

 

@[book "prop:flt-completion"]
theorem flt_completion (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    Module.Flat A (AcmpCompletion I A) ∧
    (FltFaithfullyFlat A (AcmpCompletion I A) ↔ I ≤ Ring.jacobson A) ∧
    (I ≤ Ring.jacobson A ↔ ∀ m : Ideal A, m.IsMaximal → I ≤ m) := by
  have h0 : I ≤ Ring.jacobson A ↔ ∀ m : Ideal A, m.IsMaximal → I ≤ m := by
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    rfl
  have h1 : Module.Flat A (AdicCompletion I A) := inferInstance
  refine ⟨h1, ?_, h0⟩
  rw [h0]
  refine ((flt_faithful_module A (AdicCompletion I A)).out 1 2).trans ?_
  refine forall₂_congr fun m hm => ?_
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  constructor
  · intro h
    by_contra hIm
    apply h
    obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp
      (hm.1.2 _ (lt_of_le_of_ne le_sup_right fun h2 => hIm (h2 ▸ le_sup_left)) : I ⊔ m = ⊤))
    have hcomp : IsAdicComplete (I.map (algebraMap A (AdicCompletion I A)))
        (AdicCompletion I A) := (acmp_complete I (IsNoetherian.noetherian I) A).2.2.2
    have h3 := @IsAdicComplete.le_jacobson _ _ _ hcomp _ (Ideal.mem_map_of_mem _ hi)
    have h4 := Ring.mem_jacobson_iff.mp h3 (-1)
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap A _) hc) ?_
    have h5 : algebraMap A (AdicCompletion I A) c =
        algebraMap A (AdicCompletion I A) i * -1 + 1 := by
      have h6 := congrArg (algebraMap A (AdicCompletion I A)) hic
      rw [map_add, map_one] at h6
      linear_combination h6
    rw [h5]
    exact h4
  · intro hIm h
    have h2 : (m.map (algebraMap A (AdicCompletion I A))).map
        ((Ideal.Quotient.factor hIm).comp (AdicCompletion.evalOneₐ I).toRingHom) = ⊥ := by
      rw [Ideal.map_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha
      change Ideal.Quotient.factor hIm (AdicCompletion.evalOneₐ I (algebraMap A _ a)) = 0
      rw [AlgHom.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [h, Ideal.map_top] at h2
    have _ : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
    exact top_ne_bot h2

 

 

@[book "prop:flt-pid"]
theorem flt_pid (A : Type u) (M : Type v) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [AddCommGroup M] [Module A M] :
    (Module.Flat A M ↔ ∀ x : M, (∃ a : A, a ≠ 0 ∧ a • x = 0) → x = 0) ∧
    (Module.Flat A M ↔ ∀ π : A, Irreducible π → Function.Injective fun x : M => π • x) ∧
    (Module.Finite A M → (Module.Flat A M ↔ Module.Free A M)) := by
  have h1 := flt_dedekind A M
  refine ⟨h1, ?_, fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩⟩
  rw [h1]
  constructor
  · intro h π hπ x y hxy
    refine sub_eq_zero.mp (h _ ⟨π, hπ.ne_zero, ?_⟩)
    rw [smul_sub, sub_eq_zero]
    exact hxy
  · rintro h x ⟨a, ha, hax⟩
    revert x
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl ha
    | h₂ a hu => exact fun x hx => (hu.smul_eq_zero).mp hx
    | h₃ a π ha0 hπ ih =>
      intro x hx
      refine ih ha0 x (h π hπ.irreducible ?_)
      change π • a • x = π • 0
      rw [smul_smul, smul_zero, hx]

section FibreRank

variable {A : Type u} [CommRing A]

 
noncomputable def fltFibreRank (M : Type v) [AddCommGroup M] [Module A M]
    (p : PrimeSpectrum A) : ℕ :=
  Module.finrank p.asIdeal.ResidueField (TensorProduct A p.asIdeal.ResidueField M)

 
private theorem flt_generic_rank [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : Type w) [Field K] [Algebra A K] (h : Function.Injective (algebraMap A K)) :
    Module.finrank K (TensorProduct A K M) =
      Module.finrank (FractionRing A) (TensorProduct A (FractionRing A) M) := by
  let : Algebra (FractionRing A) K := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower A (FractionRing A) K :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap h x).symm
  rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange A (FractionRing A) K K M).finrank_eq,
    Module.finrank_baseChange]

 
private theorem flt_rank_local [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    (p : PrimeSpectrum A) :
    fltFibreRank M p = Module.finrank
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
        (TensorProduct (Localization.AtPrime p.asIdeal)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
          (TensorProduct A (Localization.AtPrime p.asIdeal) M)) ∧
      fltFibreRank M (⊥ : PrimeSpectrum A) =
        Module.finrank (FractionRing (Localization.AtPrime p.asIdeal))
        (TensorProduct (Localization.AtPrime p.asIdeal)
          (FractionRing (Localization.AtPrime p.asIdeal))
          (TensorProduct A (Localization.AtPrime p.asIdeal) M)) := by
  constructor
  · exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p.asIdeal)
      p.asIdeal.ResidueField p.asIdeal.ResidueField M).finrank_eq.symm
  · rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p.asIdeal)
      (FractionRing (Localization.AtPrime p.asIdeal))
      (FractionRing (Localization.AtPrime p.asIdeal)) M).finrank_eq, fltFibreRank,
      flt_generic_rank, flt_generic_rank M (FractionRing (Localization.AtPrime p.asIdeal))]
    · rw [IsScalarTower.algebraMap_eq A (Localization.AtPrime p.asIdeal)]
      exact (IsFractionRing.injective (Localization.AtPrime p.asIdeal)
        (FractionRing (Localization.AtPrime p.asIdeal))).comp
        (IsLocalization.injective (Localization.AtPrime p.asIdeal)
          p.asIdeal.primeCompl_le_nonZeroDivisors)
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact Ideal.algebraMap_residueField_eq_zero.mp hx

 

private theorem flt_free_of_rank {R : Type u} {N : Type v} [CommRing R] [IsDomain R]
    [IsLocalRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) N) =
      Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) N)) :
    Module.Free R N := by
  let b := Module.finBasis (IsLocalRing.ResidueField R)
    (TensorProduct R (IsLocalRing.ResidueField R) N)
  have h1 : ∀ i, ∃ n : N, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] n = b i := fun i =>
    TensorProduct.mk_surjective R N (IsLocalRing.ResidueField R) IsLocalRing.residue_surjective _
  choose f hf using h1
  have h2 := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  have h3 : LinearIndependent (FractionRing R)
      (fun i => (1 : FractionRing R) ⊗ₜ[R] f i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [h])
    have h4 := Submodule.baseChange_span (R := R) (A := FractionRing R) (Set.range f)
    rw [h2, Submodule.baseChange_top] at h4
    rw [h4, ← Set.range_comp]
    exact le_rfl
  refine Module.Free.of_basis (Module.Basis.mk (v := f) ?_ h2.ge)
  rw [Fintype.linearIndependent_iff] at h3 ⊢
  intro g hg i
  refine IsFractionRing.injective R (FractionRing R) ?_
  rw [map_zero]
  refine h3 (fun i => algebraMap R (FractionRing R) (g i)) ?_ i
  have h5 := congrArg (fun n : N => (1 : FractionRing R) ⊗ₜ[R] n) hg
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_zero] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

 

private theorem flt_rank_iff_free [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (p : PrimeSpectrum A) :
    fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A) ↔
      Module.Free (Localization.AtPrime p.asIdeal)
        (TensorProduct A (Localization.AtPrime p.asIdeal) M) := by
  obtain ⟨h1, h2⟩ := flt_rank_local M p
  rw [h1, h2]
  refine ⟨flt_free_of_rank, fun h => ?_⟩
  exact Module.finrank_baseChange.trans Module.finrank_baseChange.symm

private theorem flt_flat_local [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (p : PrimeSpectrum A)
    (h : fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A)) :
    Module.Flat A (LocalizedModule p.asIdeal.primeCompl M) := by
  have h1 := (flt_rank_iff_free M p).mp h
  have h2 : Module.Flat (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) :=
    .of_linearEquiv (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M)
  have h3 : Module.Flat A (Localization.AtPrime p.asIdeal) :=
    IsLocalization.flat _ p.asIdeal.primeCompl
  exact Module.Flat.trans A (Localization.AtPrime p.asIdeal) _

 
private theorem flt_flat_of_rank [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M]
    (h : ∀ p : PrimeSpectrum A, fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A)) :
    Module.Flat A M :=
  Module.flat_of_localized_maximal _ fun P hP => flt_flat_local M ⟨P, hP.isPrime⟩ (h _)

private theorem flt_rank_of_flat [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Flat A M] (p : PrimeSpectrum A) :
    fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A) :=
  (flt_rank_iff_free M p).mpr Module.free_of_flat_of_isLocalRing

private theorem flt_smul_mono (p : Ideal A) {M : Type v} [AddCommGroup M] [Module A M]
    {N N' : Submodule A M} (h : N ≤ N') {x : M} (hx : x ∈ p • N) : x ∈ p • N' :=
  have h1 : p • N ≤ p • N' := smul_mono_right p h
  h1 hx

 
private theorem flt_tower_injective {B : Type u} {C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {L F : Type v}
    [AddCommGroup L] [AddCommGroup F] [Module A L] [Module A F] (i : L →ₗ[A] F) :
    Function.Injective ((i.baseChange B).lTensor C) ↔ Function.Injective (i.lTensor C) := by
  have h : ∀ x, TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C F
      ((i.baseChange B).lTensor C x) =
        i.lTensor C (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L x) := by
    intro x
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul b l => simp
  constructor
  · intro h1 x y hxy
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L).symm.injective (h1 ?_)
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C F).injective ?_
    rw [h, h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]
  · intro h1 x y hxy
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L).injective (h1 ?_)
    rw [← h, ← h, hxy]

 

private theorem flt_rank_of_relations [IsDomain A] [IsNoetherianRing A] {F N : Type v}
    [AddCommGroup F] [Module A F] [Module.Finite A F] [Module.Flat A F] [AddCommGroup N]
    [Module A N] (g : F →ₗ[A] N) (hg : Function.Surjective g) (p : PrimeSpectrum A)
    (h : ∀ l : LinearMap.ker g, (l : F) ∈ p.asIdeal • (⊤ : Submodule A F) →
      l ∈ p.asIdeal • (⊤ : Submodule A (LinearMap.ker g))) :
    fltFibreRank N p = fltFibreRank N (⊥ : PrimeSpectrum A) := by
  have hN : Module.Finite A N := .of_surjective g hg
  rw [flt_rank_iff_free]
  have h1 : Function.Injective ((LinearMap.ker g).subtype.baseChange (A ⧸ p.asIdeal)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨l, rfl⟩ := TensorProduct.mk_surjective A (LinearMap.ker g) (A ⧸ p.asIdeal)
      Ideal.Quotient.mk_surjective x
    rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
      ← map_one (Ideal.Quotient.mk p.asIdeal)] at hx
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul F p.asIdeal) hx
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero,
      Submodule.Quotient.mk_eq_zero] at h2
    refine (TensorProduct.quotTensorEquivQuotSMul _ p.asIdeal).injective ?_
    rw [TensorProduct.mk_apply, ← map_one (Ideal.Quotient.mk p.asIdeal),
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero,
      Submodule.Quotient.mk_eq_zero]
    exact h l h2
  have h2 : Module.Flat (A ⧸ p.asIdeal) p.asIdeal.ResidueField :=
    IsLocalization.flat _ (nonZeroDivisors (A ⧸ p.asIdeal))
  have h3 : Function.Injective ((LinearMap.ker g).subtype.lTensor p.asIdeal.ResidueField) :=
    (flt_tower_injective (B := A ⧸ p.asIdeal) _).mp
      (Module.Flat.lTensor_preserves_injective_linearMap _ h1)
  have h4 := (flt_tower_injective (B := Localization.AtPrime p.asIdeal)
    (C := p.asIdeal.ResidueField) (LinearMap.ker g).subtype).mpr h3
  have h5 : Module.Free (Localization.AtPrime p.asIdeal)
      (TensorProduct A (Localization.AtPrime p.asIdeal) F) := Module.free_of_flat_of_isLocalRing
  exact Module.free_of_lTensor_residueField_injective
    ((LinearMap.ker g).subtype.baseChange (Localization.AtPrime p.asIdeal))
    (g.baseChange (Localization.AtPrime p.asIdeal)) (LinearMap.lTensor_surjective _ hg)
    (lTensor_exact _ g.exact_subtype_ker_map hg) h4

 

private theorem flt_kill (M : Type v) [AddCommGroup M] [Module A M] (p : Ideal A) [p.IsPrime]
    (h : Module.Flat A (LocalizedModule p.primeCompl M)) (I : Ideal A)
    (w : TensorProduct A M I) (hw : I.subtype.lTensor M w = 0) : ∃ s : A, s ∉ p ∧ s • w = 0 := by
  let g := LocalizedModule.mkLinearMap p.primeCompl M
  have h1 : TensorProduct.AlgebraTensorModule.rTensor A I g w = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective ?_
    rw [map_zero]
    have h2 : I.subtype.lTensor (LocalizedModule p.primeCompl M) (g.rTensor I w) =
        g.rTensor A (I.subtype.lTensor M w) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [hw, map_zero] at h2
    exact h2
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
    (TensorProduct.AlgebraTensorModule.rTensor A I g)).mp h1
  exact ⟨s, s.2, hs⟩

end FibreRank

section Families

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {m : ℕ} (J : Ideal (MvPolynomial (Fin (m + 1)) A))

 

noncomputable def fltPiece (n : ℕ) : Submodule A (MvPolynomial (Fin (m + 1)) A ⧸ J) :=
  (homogeneousSubmodule (Fin (m + 1)) A n).map (Ideal.Quotient.mkₐ A J).toLinearMap

private theorem flt_piece_mem {n : ℕ} {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ homogeneousSubmodule (Fin (m + 1)) A n) : Ideal.Quotient.mk J f ∈ fltPiece J n :=
  ⟨f, hf, rfl⟩

private theorem flt_piece_finite (n : ℕ) : Module.Finite A (fltPiece J n) :=
  .of_fg ((homogeneousSubmodule_fg (Fin (m + 1)) A n).map _)

variable {J}

 
private noncomputable def fltProj (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (n : ℕ) : (MvPolynomial (Fin (m + 1)) A ⧸ J) →ₗ[A] fltPiece J n :=
  ((J.restrictScalars A).liftQ
    (((Ideal.Quotient.mkₐ A J).toLinearMap.comp (homogeneousComponent n)).codRestrict
      (fltPiece J n) fun f => flt_piece_mem J (homogeneousComponent_mem n f)) (by
      intro f hf
      refine Subtype.ext ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hJ hf n))).comp
    (Submodule.Quotient.restrictScalarsEquiv A J).symm.toLinearMap

private theorem flt_proj_mk (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A)) (n : ℕ)
    (f : MvPolynomial (Fin (m + 1)) A) :
    (fltProj hJ n (Ideal.Quotient.mk J f) : MvPolynomial (Fin (m + 1)) A ⧸ J) =
      Ideal.Quotient.mk J (homogeneousComponent n f) :=
  rfl

private theorem flt_proj_piece (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (n k : ℕ) (s : fltPiece J k) :
    (fltProj hJ n s : MvPolynomial (Fin (m + 1)) A ⧸ J) = if n = k then (s : _ ⧸ J) else 0 := by
  obtain ⟨s, f, hf, rfl⟩ := s
  change (fltProj hJ n (Ideal.Quotient.mk J f) : MvPolynomial (Fin (m + 1)) A ⧸ J) =
    if n = k then Ideal.Quotient.mk J f else 0
  rw [flt_proj_mk, homogeneousComponent_of_mem hf]
  split_ifs
  · rfl
  · exact map_zero _

private theorem flt_piece_flat (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    [Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J)] (n : ℕ) : Module.Flat A (fltPiece J n) :=
  .of_retract (fltPiece J n).subtype (fltProj hJ n) <| LinearMap.ext fun s => Subtype.ext <| by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, flt_proj_piece, ite_eq_left rfl,
      LinearMap.id_apply]

private theorem flt_flat_of_pieces
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (h : ∀ n, Module.Flat A (fltPiece J n)) :
    Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J) := by
  have h1 : ∀ n, (fltProj hJ n).comp (DirectSum.coeLinearMap (fltPiece J)) =
      DirectSum.component A ℕ (fun n => fltPiece J n) n := by
    intro n
    refine DirectSum.linearMap_ext _ fun k => LinearMap.ext fun s => Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, flt_proj_piece,
      LinearMap.comp_apply, DirectSum.component.of]
    by_cases hnk : k = n
    · subst hnk
      simp
    · rw [ite_eq_right (Ne.symm hnk), dite_eq_right hnk]
      rfl
  refine .of_linearEquiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fltPiece J))
    ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DirectSum.ext_component A fun n => ?_
    rw [← h1, LinearMap.comp_apply, hx, map_zero, map_zero]
  · intro s
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨∑ n ∈ Finset.range (f.totalDegree + 1), DirectSum.lof A ℕ (fun n => fltPiece J n) n
      ⟨_, flt_piece_mem J (homogeneousComponent_mem n f)⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeLinearMap_lof]
    rw [← map_sum, sum_homogeneousComponent]

 

@[book "prop:flt-hilbert"]
theorem flt_hilbert [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A)) :
    (Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J) → ∀ (n : ℕ) (p q : PrimeSpectrum A),
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) q) ∧
    (IsPrincipalIdealRing A → (∀ (n : ℕ) (p q : PrimeSpectrum A),
        fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) q) →
      Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J)) := by
  have hfin := flt_piece_finite J
  refine ⟨fun _ n p q => ?_, fun _ h => flt_flat_of_pieces hJ fun n =>
    flt_flat_of_rank _ fun p => h n p (⊥ : PrimeSpectrum A)⟩
  have := flt_piece_flat hJ n
  rw [flt_rank_of_flat, flt_rank_of_flat _ q]

 

variable (J)

 

noncomputable def fltChart (i : Fin (m + 1)) :
    Submodule A (Localization.Away (Ideal.Quotient.mk J (X i))) where
  carrier := {y | ∃ n, ∃ s ∈ fltPiece J n,
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n * y = algebraMap _ _ s}
  zero_mem' := ⟨0, 0, zero_mem _, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro y z ⟨n, _, ⟨f, hf, rfl⟩, hy⟩ ⟨k, _, ⟨g, hg, rfl⟩, hz⟩
    refine ⟨n + k, _, flt_piece_mem J (f := X i ^ k * f + X i ^ n * g) (add_mem ?_ ?_), ?_⟩
    · have h := ((isHomogeneous_X A i).pow k).mul hf
      rwa [one_mul, add_comm k n] at h
    · have h := ((isHomogeneous_X A i).pow n).mul hg
      rwa [one_mul] at h
    · rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      change _ = _ ^ k * algebraMap _ _ ((Ideal.Quotient.mkₐ A J).toLinearMap f) +
        _ ^ n * algebraMap _ _ ((Ideal.Quotient.mkₐ A J).toLinearMap g)
      rw [← hy, ← hz]
      ring
  smul_mem' := by
    rintro a y ⟨n, s, hs, hy⟩
    refine ⟨n, a • s, Submodule.smul_mem _ a hs, ?_⟩
    rw [mul_smul_comm, hy]
    exact (map_smul (IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
      (Localization.Away (Ideal.Quotient.mk J (X i)))) a s).symm

variable (i : Fin (m + 1))

private theorem flt_unit (n : ℕ) (y : Localization.Away (Ideal.Quotient.mk J (X i))) :
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
      (IsLocalization.Away.invSelf (Ideal.Quotient.mk J (X i)) ^ n * y) = y := by
  rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

 
private noncomputable def fltToChart (n : ℕ) : fltPiece J n →ₗ[A] fltChart J i :=
  ((LinearMap.mulLeft A
      ((IsLocalization.Away.invSelf (Ideal.Quotient.mk J (X i)) :
        Localization.Away (Ideal.Quotient.mk J (X i))) ^ n)).comp
    ((IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
      (Localization.Away (Ideal.Quotient.mk J (X i)))).toLinearMap.comp
      (fltPiece J n).subtype)).codRestrict _ fun s => ⟨n, s, s.2, flt_unit J i n _⟩

private theorem flt_toChart_mul (n : ℕ) (s : fltPiece J n) :
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
      (fltToChart J i n s : Localization.Away (Ideal.Quotient.mk J (X i))) =
        algebraMap _ _ (s : MvPolynomial (Fin (m + 1)) A ⧸ J) :=
  flt_unit J i n _

private theorem flt_chart_ext (n : ℕ) {y z : fltChart J i}
    (h : algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
        (y : Localization.Away (Ideal.Quotient.mk J (X i))) =
      algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n * z) : y = z := by
  refine Subtype.ext ?_
  rw [← flt_unit J i n (y : Localization.Away (Ideal.Quotient.mk J (X i))),
    ← flt_unit J i n (z : Localization.Away (Ideal.Quotient.mk J (X i))), mul_left_comm, h,
    mul_left_comm]

private theorem flt_toChart_surj (y : fltChart J i) :
    ∃ (n : ℕ) (s : fltPiece J n), fltToChart J i n s = y := by
  obtain ⟨y, n, s, hs, h⟩ := y
  exact ⟨n, ⟨s, hs⟩, flt_chart_ext J i n ((flt_toChart_mul J i n _).trans h.symm)⟩

 
private noncomputable def fltShift (n k : ℕ) : fltPiece J n →ₗ[A] fltPiece J (n + k) :=
  ((LinearMap.mulLeft A (Ideal.Quotient.mk J (X i) ^ k)).comp
    (fltPiece J n).subtype).codRestrict _ (by
      rintro ⟨_, f, hf, rfl⟩
      have h := ((isHomogeneous_X A i).pow k).mul hf
      rw [one_mul, add_comm k n] at h
      have h1 := flt_piece_mem J h
      rwa [map_mul, map_pow] at h1)

private theorem flt_toChart_shift (n k : ℕ) :
    (fltToChart J i (n + k)).comp (fltShift J i n k) = fltToChart J i n := by
  refine LinearMap.ext fun s => flt_chart_ext J i (n + k) ?_
  rw [LinearMap.comp_apply, flt_toChart_mul]
  change algebraMap _ _ (Ideal.Quotient.mk J (X i) ^ k * (s : _ ⧸ J)) = _
  rw [map_mul, map_pow, ← flt_toChart_mul J i n s]
  ring

private theorem flt_toChart_zero (n : ℕ) (s : fltPiece J n) (h : fltToChart J i n s = 0) :
    ∃ k, fltShift J i n k s = 0 := by
  have h1 := flt_toChart_mul J i n s
  rw [h, ZeroMemClass.coe_zero, mul_zero] at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk J (X i))) _ _).mp h1.symm
  exact ⟨k, Subtype.ext hk⟩

private theorem flt_chart_range (I : Ideal A) (z : TensorProduct A (fltChart J i) I) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ w, (fltToChart J i n).rTensor I w = z := by
  induction z with
  | tmul y a =>
    obtain ⟨n, s, rfl⟩ := flt_toChart_surj J i y
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨fltShift J i n k s ⊗ₜ a, ?_⟩
    rw [LinearMap.rTensor_tmul, ← LinearMap.comp_apply, flt_toChart_shift]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun n hn => ?_⟩
    obtain ⟨v, rfl⟩ := ha n (le_of_max_le_left hn)
    obtain ⟨w, rfl⟩ := hb n (le_of_max_le_right hn)
    exact ⟨v + w, map_add _ _ _⟩

private theorem flt_rid_natural {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (f : M →ₗ[A] N) (t : TensorProduct A M A) :
    TensorProduct.rid A N (f.rTensor A t) = f (TensorProduct.rid A M t) := by
  induction t with
  | tmul x a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem flt_square {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (f : M →ₗ[A] N) (I : Ideal A) (w : TensorProduct A M I) :
    I.subtype.lTensor N (f.rTensor I w) = f.rTensor A (I.subtype.lTensor M w) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

 

private theorem flt_chart_flat [IsDomain A]
    (h : ∀ p : PrimeSpectrum A, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A)) :
    Module.Flat A (fltChart J i) := by
  have hfin := flt_piece_finite J
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have key : ∀ p : Ideal A, p.IsPrime → ∃ s : A, s ∉ p ∧ s • z = 0 := by
    intro p hp
    obtain ⟨a, ha⟩ := h ⟨p, hp⟩
    obtain ⟨b, hb⟩ := flt_chart_range J i I z
    obtain ⟨w, rfl⟩ := hb (max a b) (le_max_right _ _)
    rw [flt_square] at hz
    have h1 := congrArg (TensorProduct.rid A _) hz
    rw [flt_rid_natural] at h1
    replace h1 := h1.trans (TensorProduct.rid A _).map_zero
    obtain ⟨k, hk⟩ := flt_toChart_zero J i _ _ h1
    rw [← flt_rid_natural] at hk
    replace hk := (TensorProduct.rid A _).map_eq_zero_iff.mp hk
    rw [← flt_square] at hk
    obtain ⟨s, hs, h2⟩ := flt_kill _ p
      (flt_flat_local _ ⟨p, hp⟩ (ha _ ((le_max_left a b).trans (Nat.le_add_right _ k)))) I _ hk
    refine ⟨s, hs, ?_⟩
    rw [← flt_toChart_shift J i (max a b) k, LinearMap.rTensor_comp, LinearMap.comp_apply,
      ← map_smul, h2, map_zero]
  by_contra hne
  have h1 : LinearMap.ker (LinearMap.toSpanSingleton A _ z) ≠ ⊤ := by
    intro h2
    refine hne ?_
    have h3 : (1 : A) ∈ LinearMap.ker (LinearMap.toSpanSingleton A _ z) := h2 ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h3
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h1
  obtain ⟨s, hs, h2⟩ := key M hM.isPrime
  exact hs (hle (LinearMap.mem_ker.mpr h2))

 

variable {J} (p : Ideal A)

private theorem flt_smul_mul (c : MvPolynomial (Fin (m + 1)) A)
    (N : Ideal (MvPolynomial (Fin (m + 1)) A)) {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ p • N.restrictScalars A) : c * f ∈ p • N.restrictScalars A := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft A c) hf
  rw [Submodule.map_smul''] at h
  refine flt_smul_mono p ?_ h
  rintro _ ⟨g, hg, rfl⟩
  exact N.mul_mem_left c hg

private theorem flt_smul_component (N : Submodule A (MvPolynomial (Fin (m + 1)) A)) (n : ℕ)
    (hN : ∀ f ∈ N, homogeneousComponent n f ∈ N) {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ p • N) : homogeneousComponent n f ∈ p • N := by
  have h := Submodule.mem_map_of_mem (f := homogeneousComponent n) hf
  rw [Submodule.map_smul''] at h
  refine flt_smul_mono p ?_ h
  rintro _ ⟨g, hg, rfl⟩
  exact hN g hg

private theorem flt_relation_hom (hflat : Module.Flat A (fltChart J i)) {d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) A} (hd : f ∈ homogeneousSubmodule (Fin (m + 1)) A d)
    (hfJ : f ∈ J) (hf : f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))) :
    ∃ N, X i ^ N * f ∈ p • J.restrictScalars A := by
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum p id f).mp
    (by rwa [Set.range_id, Submodule.span_univ])
  let g : a.support → MvPolynomial (Fin (m + 1)) A := fun j => homogeneousComponent d j.1
  have hg : ∀ j, g j ∈ homogeneousSubmodule (Fin (m + 1)) A d := fun j =>
    homogeneousComponent_mem d _
  have hfg : f = ∑ j, a j.1 • g j := by
    have h1 := homogeneousComponent_of_mem (m := d) hd
    rw [ite_eq_left rfl, ← hsum, Finsupp.sum, map_sum] at h1
    rw [← hsum, Finsupp.sum, ← h1, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  let y : a.support → fltChart J i := fun j =>
    fltToChart J i d ⟨_, flt_piece_mem J (hg j)⟩
  have hy : ∑ j, a j.1 • y j = 0 := by
    have h1 : ∑ j, a j.1 • (⟨_, flt_piece_mem J (hg j)⟩ : fltPiece J d) = 0 := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr hfJ
      rw [hfg, map_sum] at h2
      exact h2
    have h2 := congrArg (fltToChart J i d) h1
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  obtain ⟨k, b, z, hyz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  have hz : ∀ l, ∃ (e : ℕ) (h : MvPolynomial (Fin (m + 1)) A),
      algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ e *
        (z l : Localization.Away (Ideal.Quotient.mk J (X i))) =
          algebraMap _ _ (Ideal.Quotient.mk J h) := by
    intro l
    obtain ⟨e, _, ⟨h, _, rfl⟩, he⟩ := (z l).2
    exact ⟨e, h, he⟩
  choose e h he using hz
  let E := ∑ l, e l
  let H : Fin k → MvPolynomial (Fin (m + 1)) A := fun l => X i ^ (E - e l) * h l
  have hH : ∀ l, algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ E *
      (z l : Localization.Away (Ideal.Quotient.mk J (X i))) =
        algebraMap _ _ (Ideal.Quotient.mk J (H l)) := by
    intro l
    have h1 : e l ≤ E := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    rw [map_mul, map_mul, map_pow, map_pow, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
  let W : a.support → MvPolynomial (Fin (m + 1)) A := fun j =>
    X i ^ E * g j - X i ^ d * ∑ l, b j l • H l
  have hW : ∀ j, ∃ N, X i ^ N * W j ∈ J := by
    intro j
    have h1 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (X i)))
        (Ideal.Quotient.mk J (W j)) = 0 := by
      have h2 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (X i)))
          (Ideal.Quotient.mk J (∑ l, b j l • H l)) =
            algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ E * (y j).1 := by
        rw [hyz j, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [SetLike.val_smul, mul_smul_comm, hH]
        exact map_smul ((IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
          (Localization.Away (Ideal.Quotient.mk J (X i)))).comp (Ideal.Quotient.mkₐ A J))
            (b j l) (H l)
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, h2, map_pow, map_pow, map_pow,
        map_pow, ← flt_toChart_mul J i d ⟨_, flt_piece_mem J (hg j)⟩]
      ring
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk J (X i))) _ _).mp h1
    refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact hN
  choose N hN using hW
  have hrel : ∑ j, a j.1 • ∑ l, b j l • H l = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, hb l, zero_smul]
  have hfW : X i ^ (∑ j, N j) * (X i ^ E * f) = ∑ j, a j.1 • (X i ^ (∑ j, N j) * W j) := by
    have h1 : ∑ j, a j.1 • W j = X i ^ E * f := by
      simp only [W, smul_sub, ← mul_smul_comm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel, ← hfg, mul_zero,
        sub_zero]
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  refine ⟨(∑ j, N j) + E, ?_⟩
  rw [pow_add, mul_assoc, hfW]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (ha j.1) ?_
  have h1 : N j ≤ ∑ j, N j := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  change X i ^ (∑ j, N j) * W j ∈ J
  rw [← Nat.sub_add_cancel h1, pow_add, mul_assoc]
  exact J.mul_mem_left _ (hN j)

private theorem flt_relation (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : Module.Flat A (fltChart J i)) {f : MvPolynomial (Fin (m + 1)) A}
    (hfJ : f ∈ J) (hf : f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))) :
    ∃ N, X i ^ N * f ∈ p • J.restrictScalars A := by
  have h : ∀ d, ∃ N, X i ^ N * homogeneousComponent d f ∈ p • J.restrictScalars A := fun d =>
    flt_relation_hom i p hflat (homogeneousComponent_mem d f)
      (homogeneousComponent_mem_of_mem hJ hfJ d)
      (flt_smul_component p ⊤ d (fun _ _ => Submodule.mem_top) hf)
  choose N hN using h
  refine ⟨∑ d ∈ Finset.range (f.totalDegree + 1), N d, ?_⟩
  nth_rewrite 2 [← sum_homogeneousComponent f]
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hd), pow_add,
    mul_assoc]
  exact flt_smul_mul p _ J (hN d)

private theorem flt_relation_large [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : ∀ i, Module.Flat A (fltChart J i)) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ homogeneousSubmodule (Fin (m + 1)) A n, f ∈ J →
        f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A)) →
          f ∈ p • J.restrictScalars A := by
  let Q : Ideal (MvPolynomial (Fin (m + 1)) A) :=
    { carrier := {f | f ∈ J ∧ f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))}
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
      smul_mem' := fun c f hf => ⟨J.mul_mem_left c hf.1, flt_smul_mul p c ⊤ hf.2⟩ }
  let K : Ideal (MvPolynomial (Fin (m + 1)) A) :=
    { carrier := {c | ∀ f ∈ Q, c * f ∈ p • J.restrictScalars A}
      zero_mem' := fun f _ => by
        rw [zero_mul]
        exact zero_mem _
      add_mem' := fun ha hb f hf => by
        rw [add_mul]
        exact add_mem (ha f hf) (hb f hf)
      smul_mem' := fun c a ha f hf => by
        rw [smul_eq_mul, mul_assoc]
        exact flt_smul_mul p c J (ha f hf) }
  obtain ⟨s, hs⟩ : Q.FG := IsNoetherian.noetherian Q
  have h1 : idealOfVars (Fin (m + 1)) A ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h2 : ∀ f : s, ∃ N, X i ^ N * f.1 ∈ p • J.restrictScalars A := fun f => by
      have h3 : f.1 ∈ Q := hs ▸ Submodule.subset_span f.2
      exact flt_relation i p hJ (hflat i) h3.1 h3.2
    choose N hN using h2
    refine ⟨∑ f, N f, fun f hf => ?_⟩
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨f, hf⟩)), pow_add, mul_assoc]
      exact flt_smul_mul p _ J (hN ⟨f, hf⟩)
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, mul_left_comm]
      exact flt_smul_mul p c J hx
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (IsNoetherian.noetherian _)
  refine ⟨M + ∑ f ∈ s, f.totalDegree + 1, fun n hn u hu huJ hup => ?_⟩
  have huQ : u ∈ Submodule.span (MvPolynomial (Fin (m + 1)) A)
      (s : Set (MvPolynomial (Fin (m + 1)) A)) := by
    have h2 : u ∈ Q := ⟨huJ, hup⟩
    rwa [← hs] at h2
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp huQ
  have h2 := homogeneousComponent_of_mem (m := n) hu
  rw [ite_eq_left rfl] at h2
  rw [← h2, ← hc, map_sum]
  refine Submodule.sum_mem _ fun f hf => ?_
  have hfQ : f ∈ Q := hs ▸ Submodule.subset_span hf
  let lo := ∑ e ∈ Finset.range M, homogeneousComponent e (c f)
  have hlo : lo.totalDegree ≤ M := by
    refine totalDegree_finsetSum_le fun e he => ?_
    exact ((homogeneousComponent_mem e (c f)).totalDegree_le).trans (Finset.mem_range.mp he).le
  have hhi : c f - lo ∈ idealOfVars (Fin (m + 1)) A ^ M := by
    rw [mem_pow_idealOfVars_iff]
    intro x hx
    by_contra hlt
    refine (mem_support_iff.mp hx) ?_
    rw [coeff_sub, coeff_sum]
    simp only [coeff_homogeneousComponent]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (not_le.mp hlt)), sub_self]
  have h3 : c f • f = lo * f + (c f - lo) * f := by
    rw [smul_eq_mul]
    ring
  have h4 : homogeneousComponent n (lo * f) = 0 := by
    refine homogeneousComponent_eq_zero n _ ((totalDegree_mul _ _).trans_lt ?_)
    have := Finset.single_le_sum (f := fun f : MvPolynomial (Fin (m + 1)) A => f.totalDegree)
      (fun _ _ => Nat.zero_le _) hf
    omega
  rw [h3, map_add, h4, zero_add]
  exact flt_smul_component p _ n (fun g hg => homogeneousComponent_mem_of_mem hJ hg n)
    (hM hhi f hfQ)

private theorem flt_rank_large [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : ∀ i, Module.Flat A (fltChart J i)) (p : PrimeSpectrum A) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A) := by
  obtain ⟨n₀, h⟩ := flt_relation_large p.asIdeal hJ hflat
  refine ⟨n₀, fun n hn => ?_⟩
  have hF : Module.Finite A (homogeneousSubmodule (Fin (m + 1)) A n) :=
    .of_fg (homogeneousSubmodule_fg (Fin (m + 1)) A n)
  have hF1 : Module.Flat A (homogeneousSubmodule (Fin (m + 1)) A n) :=
    .of_retract (homogeneousSubmodule (Fin (m + 1)) A n).subtype
      ((homogeneousComponent n).codRestrict _ (homogeneousComponent_mem n)) <|
      LinearMap.ext fun s => Subtype.ext <|
        (homogeneousComponent_of_mem s.2).trans (ite_eq_left rfl)
  let g : homogeneousSubmodule (Fin (m + 1)) A n →ₗ[A] fltPiece J n :=
    (Ideal.Quotient.mkₐ A J).toLinearMap.submoduleMap _
  have hker : ∀ f : homogeneousSubmodule (Fin (m + 1)) A n, f ∈ LinearMap.ker g ↔ f.1 ∈ J := by
    intro f
    rw [LinearMap.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact Subtype.ext_iff
  refine flt_rank_of_relations g (LinearMap.submoduleMap_surjective _ _) p fun l hl => ?_
  have h1 : l.1.1 ∈ p.asIdeal • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A)) := by
    have h2 := Submodule.mem_map_of_mem
      (f := (homogeneousSubmodule (Fin (m + 1)) A n).subtype) hl
    rw [Submodule.map_smul''] at h2
    exact flt_smul_mono _ le_top h2
  have h2 := h n hn l.1.1 l.1.2 ((hker _).mp l.2) h1
  let ρ : J.restrictScalars A →ₗ[A] LinearMap.ker g :=
    (((homogeneousComponent n).comp (J.restrictScalars A).subtype).codRestrict
      (homogeneousSubmodule (Fin (m + 1)) A n) fun f => homogeneousComponent_mem n _).codRestrict
      (LinearMap.ker g) fun f => (hker _).mpr (homogeneousComponent_mem_of_mem hJ f.2 n)
  have h3 : p.asIdeal • J.restrictScalars A = (p.asIdeal •
      (⊤ : Submodule A (J.restrictScalars A))).map (J.restrictScalars A).subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [h3] at h2
  obtain ⟨j, hj, hjl⟩ := h2
  have h4 := Submodule.mem_map_of_mem (f := ρ) hj
  rw [Submodule.map_smul''] at h4
  have h5 : ρ j = l := by
    refine Subtype.ext (Subtype.ext ?_)
    change homogeneousComponent n (j : MvPolynomial (Fin (m + 1)) A) = l.1.1
    have h6 : (j : MvPolynomial (Fin (m + 1)) A) = l.1.1 := hjl
    rw [h6, homogeneousComponent_of_mem l.1.2, ite_eq_left rfl]
  rw [← h5]
  exact flt_smul_mono _ le_top h4

 

@[book "thm:flt-hilbert-polynomial"]
theorem flt_hilbert_polynomial [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (P : PrimeSpectrum A → Polynomial ℚ)
    (hP : ∀ p, HsamEventually (fun n => fltFibreRank (fltPiece J n) p) (P p)) :
    (∀ i, Module.Flat A (fltChart J i)) ↔ ∀ p q, P p = P q := by
  constructor
  · intro h
    have h1 : ∀ p, P p = P (⊥ : PrimeSpectrum A) := by
      intro p
      obtain ⟨a, ha⟩ := flt_rank_large hJ h p
      obtain ⟨b, hb⟩ := hP p
      refine hsam_eventually_unique
        (h := fun n => fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A))
        ⟨max a b, fun n hn => ?_⟩ (hP ⊥)
      exact (congrArg Nat.cast (ha n (le_of_max_le_left hn))).symm.trans
        (hb n (le_of_max_le_right hn))
    intro p q
    rw [h1 p, h1 q]
  · intro h i
    refine flt_chart_flat J i fun p => ?_
    obtain ⟨a, ha⟩ := hP p
    obtain ⟨b, hb⟩ := hP ⊥
    refine ⟨max a b, fun n hn => ?_⟩
    have h1 := (ha n (le_of_max_le_left hn)).trans
      ((congrArg _ (h p ⊥)).trans (hb n (le_of_max_le_right hn)).symm)
    exact Nat.cast_injective (R := ℚ) h1

end Families

end Math3.A7
```
-/

/-!
## A7 Chapter 13: Gröbner bases

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A7/Ch13GroebnerBases.lean) · 21 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 13 of A7 Commutative Algebra. A polynomial in `P = k[x₁, …, xₙ]` is an
element of `MvPolynomial σ k`, where `σ` is the set of the variables, and a monomial is given by its
exponent, a function `σ →₀ ℕ`. A monomial order of the book is `GrobOrder`. It is the same as
Mathlib's `MonomialOrder` when there are finitely many variables, by `GrobOrder.toMonomialOrder` and
`grobOrderOf`, and the other statements use `MonomialOrder`. The division algorithm `grobDiv` is the
one of the book, and a Gröbner basis is `GrobBasis`.

All the statements of the chapter with a label are stated here.

```text
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Relation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.TFAE
import Math3.A7.Ch06Nullstellensatz

 

namespace Math3.A7

open MvPolynomial

universe u v

 

 

@[book "def:grob-monomial-order"]
structure GrobOrder (σ : Type u) where
   
  lin : LinearOrder (σ →₀ ℕ)
   
  add_lt : ∀ a b c : σ →₀ ℕ, lin.lt b a → lin.lt (b + c) (a + c)
   
  zero_le : ∀ a : σ →₀ ℕ, lin.le 0 a

namespace GrobOrder

variable {σ : Type u} (O : GrobOrder σ)

theorem add_le {a b : σ →₀ ℕ} (c : σ →₀ ℕ) (h : O.lin.le b a) :
    O.lin.le (b + c) (a + c) := by
  rcases @lt_or_eq_of_le _ O.lin.toPartialOrder _ _ h with h1 | h1
  · exact @le_of_lt _ O.lin.toPreorder _ _ (O.add_lt a b c h1)
  · rw [h1]
    exact O.lin.le_refl _

 
theorem le_of_le {a b : σ →₀ ℕ} (h : b ≤ a) : O.lin.le b a := by
  have h1 := O.add_le b (O.zero_le (a - b))
  rwa [zero_add, tsub_add_cancel_of_le h] at h1

 
theorem no_descent [Finite σ] (f : ℕ → σ →₀ ℕ) : ¬∀ n, O.lin.lt (f (n + 1)) (f n) := by
  intro h
  have h1 : ∀ i j, i < j → O.lin.lt (f j) (f i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact h i
    | succ j _ ih => exact @lt_trans _ O.lin.toPreorder _ _ _ (h j) ih
  have hw : WellQuasiOrdered (fun a b : σ →₀ ℕ => a ≤ b) := wellQuasiOrdered_le
  obtain ⟨i, j, hij, hle⟩ := hw f
  exact @lt_irrefl _ O.lin.toPreorder _
    (@lt_of_lt_of_le _ O.lin.toPreorder _ _ _ (h1 i j hij) (O.le_of_le hle))

theorem wellFounded [Finite σ] : WellFounded O.lin.lt := by
  let _ := O.lin
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun f => ?_⟩
  exact O.no_descent f.1 f.2

end GrobOrder

 

@[book "prop:grob-well-ordered"]
theorem grob_well_ordered {σ : Type u} [Finite σ] (O : GrobOrder σ) :
    (∀ M : Set (σ →₀ ℕ), M.Nonempty → ∃ a ∈ M, ∀ b ∈ M, O.lin.le a b) ∧
      ¬∃ f : ℕ → σ →₀ ℕ, ∀ n, O.lin.lt (f (n + 1)) (f n) := by
  refine ⟨fun M hM => ?_, fun ⟨f, hf⟩ => O.no_descent f hf⟩
  let _ := O.lin
  refine ⟨O.wellFounded.min M hM, O.wellFounded.min_mem M hM, fun b hb => ?_⟩
  exact (@not_lt _ O.lin _ _).mp (O.wellFounded.not_lt_min M hb)

 
def GrobOrder.Syn {σ : Type u} (_ : GrobOrder σ) : Type u := σ →₀ ℕ

noncomputable instance {σ : Type u} (O : GrobOrder σ) : AddCommMonoid O.Syn :=
  inferInstanceAs (AddCommMonoid (σ →₀ ℕ))

noncomputable instance {σ : Type u} (O : GrobOrder σ) : LinearOrder O.Syn :=
  O.lin

instance {σ : Type u} (O : GrobOrder σ) : IsOrderedAddMonoid O.Syn where
  add_le_add_left _ _ h c := O.add_le c h

instance {σ : Type u} [Finite σ] (O : GrobOrder σ) : WellFoundedLT O.Syn :=
  ⟨O.wellFounded.apply⟩

 
noncomputable def GrobOrder.toMonomialOrder {σ : Type u} [Finite σ] (O : GrobOrder σ) :
    MonomialOrder σ where
  syn := O.Syn
  toSyn := { toEquiv := Equiv.refl (σ →₀ ℕ), map_add' := fun _ _ => rfl }
  toSyn_monotone := fun _ _ h => O.le_of_le h

theorem GrobOrder.toMonomialOrder_lt {σ : Type u} [Finite σ] (O : GrobOrder σ) (a b : σ →₀ ℕ) :
    O.toMonomialOrder.toSyn a < O.toMonomialOrder.toSyn b ↔ O.lin.lt a b :=
  Iff.rfl

 
noncomputable def grobOrderOf {σ : Type u} (m : MonomialOrder σ) : GrobOrder σ where
  lin := LinearOrder.lift' m.toSyn m.toSyn.injective
  add_lt a b c h := by
    change m.toSyn (b + c) < m.toSyn (a + c)
    rw [map_add, map_add]
    exact add_lt_add_left (show m.toSyn b < m.toSyn a from h) _
  zero_le a := by
    change m.toSyn 0 ≤ m.toSyn a
    rw [map_zero]
    exact m.zero_le _

 

section Basics

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

 

@[book "def:grob-leading-term"]
noncomputable def grobLT (f : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f) (m.leadingCoeff f)

 
noncomputable def grobLM (f : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f) 1

 

theorem grob_leading_term {f : MvPolynomial σ k} (hf : f ≠ 0) :
    m.degree f ∈ f.support ∧ (∀ c ∈ f.support, m.toSyn c ≤ m.toSyn (m.degree f)) ∧
      m.leadingCoeff f = f.coeff (m.degree f) ∧ m.leadingCoeff f ≠ 0 ∧
        grobLT m f = C (m.leadingCoeff f) * grobLM m f := by
  refine ⟨m.degree_mem_support hf, fun c hc => m.le_degree hc, rfl,
    m.leadingCoeff_ne_zero_iff.mpr hf, ?_⟩
  rw [grobLT, grobLM, C_mul_monomial, mul_one]

 
noncomputable def grobDeg (f : MvPolynomial σ k) : WithBot m.syn :=
  m.toWithBotSyn (m.withBotDegree f)

@[simp]
theorem grob_deg_zero : grobDeg m (0 : MvPolynomial σ k) = ⊥ := by
  simp [grobDeg]

theorem grob_deg_of_ne {f : MvPolynomial σ k} (hf : f ≠ 0) :
    grobDeg m f = (m.toSyn (m.degree f) : WithBot m.syn) := by
  rw [grobDeg, (m.withBotDegree_eq_coe_degree_iff f).mpr hf]
  rfl

theorem grob_deg_eq_bot {f : MvPolynomial σ k} : grobDeg m f = ⊥ ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    rw [grob_deg_of_ne m hf] at h
    exact WithBot.coe_ne_bot h
  · rintro rfl
    exact grob_deg_zero m

theorem grob_deg_mul (f g : MvPolynomial σ k) :
    grobDeg m (f * g) = grobDeg m f + grobDeg m g := by
  rw [grobDeg, m.withBotDegree_mul, map_add]
  rfl

theorem grob_deg_add (f g : MvPolynomial σ k) :
    grobDeg m (f + g) ≤ max (grobDeg m f) (grobDeg m g) :=
  m.withBotDegree_add_le f g

theorem grob_deg_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    grobDeg m (∑ i ∈ s, f i) ≤ s.sup fun i => grobDeg m (f i) :=
  m.withBotDegree_sum_le

theorem grob_deg_neg (f : MvPolynomial σ k) : grobDeg m (-f) = grobDeg m f := by
  rw [grobDeg, m.withBotDegree_neg]
  rfl

theorem grob_deg_sub (f g : MvPolynomial σ k) :
    grobDeg m (f - g) ≤ max (grobDeg m f) (grobDeg m g) := by
  rw [sub_eq_add_neg, ← grob_deg_neg m g]
  exact grob_deg_add m f (-g)

theorem grob_deg_monomial (d : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    grobDeg m (monomial d c) = (m.toSyn d : WithBot m.syn) := by
  classical
  rw [grob_deg_of_ne m (by rwa [Ne, monomial_eq_zero]), m.degree_monomial, ite_eq_right hc]

theorem grob_deg_monomial_le (d : σ →₀ ℕ) (c : k) :
    grobDeg m (monomial d c) ≤ (m.toSyn d : WithBot m.syn) := by
  by_cases hc : c = 0
  · rw [hc, monomial_zero, grob_deg_zero]
    exact bot_le
  · exact (grob_deg_monomial m d hc).le

theorem grob_coe_le_deg {f : MvPolynomial σ k} {c : σ →₀ ℕ} (hc : c ∈ f.support) :
    (m.toSyn c : WithBot m.syn) ≤ grobDeg m f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hc
  rw [grob_deg_of_ne m hf]
  exact WithBot.coe_le_coe.mpr (m.le_degree hc)

 
theorem grob_deg_lt_of_coeff {f : MvPolynomial σ k} {d : σ →₀ ℕ}
    (h : grobDeg m f ≤ (m.toSyn d : WithBot m.syn)) (h0 : f.coeff d = 0) :
    grobDeg m f < (m.toSyn d : WithBot m.syn) := by
  refine lt_of_le_of_ne h fun he => ?_
  by_cases hf : f = 0
  · rw [hf, grob_deg_zero] at he
    exact WithBot.bot_ne_coe he
  · rw [grob_deg_of_ne m hf, WithBot.coe_inj, m.toSyn.injective.eq_iff] at he
    exact m.leadingCoeff_ne_zero_iff.mpr hf (by rw [MonomialOrder.leadingCoeff, he, h0])

 
theorem grob_deg_sub_lt {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : m.degree g = m.degree f) (hc : m.leadingCoeff g = m.leadingCoeff f) :
    grobDeg m (f - g) < grobDeg m f := by
  rw [grob_deg_of_ne m hf]
  refine grob_deg_lt_of_coeff m ?_ ?_
  · refine (grob_deg_sub m f g).trans (max_le (grob_deg_of_ne m hf).le ?_)
    rw [grob_deg_of_ne m hg, hd]
  · have h1 : g.coeff (m.degree f) = f.coeff (m.degree f) := by
      rw [← hd]
      change m.leadingCoeff g = _
      rw [hc, hd]
      rfl
    rw [coeff_sub, h1, sub_self]

 

variable {s : ℕ}

open Classical in
 
noncomputable def grobIdx (g : Fin s → MvPolynomial σ k) (p : MvPolynomial σ k) : Finset (Fin s) :=
  Finset.univ.filter fun i => g i ≠ 0 ∧ m.degree (g i) ≤ m.degree p

theorem grob_mem_idx {g : Fin s → MvPolynomial σ k} {p : MvPolynomial σ k} {i : Fin s} :
    i ∈ grobIdx m g p ↔ g i ≠ 0 ∧ m.degree (g i) ≤ m.degree p := by
  simp [grobIdx]

 
noncomputable def grobQuo (p g : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree p - m.degree g) (m.leadingCoeff p * (m.leadingCoeff g)⁻¹)

theorem grob_quo_mul {p g : MvPolynomial σ k} (hp : p ≠ 0) (hg : g ≠ 0)
    (h : m.degree g ≤ m.degree p) :
    grobQuo m p g * g ≠ 0 ∧ m.degree (grobQuo m p g * g) = m.degree p ∧
      m.leadingCoeff (grobQuo m p g * g) = m.leadingCoeff p := by
  classical
  have hp' := m.leadingCoeff_ne_zero_iff.mpr hp
  have hg' := m.leadingCoeff_ne_zero_iff.mpr hg
  have hc : m.leadingCoeff p * (m.leadingCoeff g)⁻¹ ≠ 0 := mul_ne_zero hp' (inv_ne_zero hg')
  have hq : grobQuo m p g ≠ 0 := by rwa [grobQuo, Ne, monomial_eq_zero]
  refine ⟨mul_ne_zero hq hg, ?_, ?_⟩
  · rw [m.degree_mul hq hg, grobQuo, m.degree_monomial, ite_eq_right hc, tsub_add_cancel_of_le h]
  · rw [m.leadingCoeff_mul, grobQuo, m.leadingCoeff_monomial, inv_mul_cancel_right₀ hg']

theorem grob_deg_sub_quo {p g : MvPolynomial σ k} (hp : p ≠ 0) (hg : g ≠ 0)
    (h : m.degree g ≤ m.degree p) : grobDeg m (p - grobQuo m p g * g) < grobDeg m p := by
  obtain ⟨h1, h2, h3⟩ := grob_quo_mul m hp hg h
  exact grob_deg_sub_lt m hp h1 h2 h3

theorem grob_deg_sub_LT {p : MvPolynomial σ k} (hp : p ≠ 0) :
    grobDeg m (p - grobLT m p) < grobDeg m p :=
  grob_deg_sub_lt m hp ((m.leadingTerm_eq_zero_iff p).not.mpr hp) (m.degree_leadingTerm p)
    (m.leadingCoeff_leadingTerm p)

open Classical in
 

noncomputable def grobDiv (g : Fin s → MvPolynomial σ k) (p : MvPolynomial σ k) :
    (Fin s → MvPolynomial σ k) × MvPolynomial σ k :=
  if hp : p = 0 then (0, 0)
  else if h : (grobIdx m g p).Nonempty then
    let i := (grobIdx m g p).min' h
    let d := grobDiv g (p - grobQuo m p (g i) * g i)
    (d.1 + Pi.single i (grobQuo m p (g i)), d.2)
  else
    let d := grobDiv g (p - grobLT m p)
    (d.1, d.2 + grobLT m p)
termination_by wellFounded_lt.wrap (grobDeg m p)
decreasing_by
  · have h1 := (grob_mem_idx m).mp ((grobIdx m g p).min'_mem h)
    exact grob_deg_sub_quo m hp h1.1 h1.2
  · exact grob_deg_sub_LT m hp

 
noncomputable def grobRem (g : Fin s → MvPolynomial σ k) (f : MvPolynomial σ k) :
    MvPolynomial σ k :=
  (grobDiv m g f).2

theorem grob_div_spec (g : Fin s → MvPolynomial σ k) (f : MvPolynomial σ k) :
    f = ∑ i, (grobDiv m g f).1 i * g i + (grobDiv m g f).2 ∧
      (∀ c ∈ (grobDiv m g f).2.support, ∀ i, g i ≠ 0 → ¬m.degree (g i) ≤ c) ∧
        (∀ i, grobDeg m ((grobDiv m g f).1 i * g i) ≤ grobDeg m f) ∧
          grobDeg m (grobDiv m g f).2 ≤ grobDeg m f := by
  classical
  induction hd : grobDeg m f using WellFoundedLT.induction generalizing f with
  | ind d ih =>
  subst hd
  rw [grobDiv]
  split_ifs with hp h
  · subst hp
    simp
  · have h1 := (grob_mem_idx m).mp ((grobIdx m g f).min'_mem h)
    set i := (grobIdx m g f).min' h
    set p' := f - grobQuo m f (g i) * g i with hp'
    have hlt : grobDeg m p' < grobDeg m f := grob_deg_sub_quo m hp h1.1 h1.2
    obtain ⟨a1, a2, a3, a4⟩ := ih _ hlt p' rfl
    refine ⟨?_, a2, fun j => ?_, a4.trans hlt.le⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ j, (Pi.single i (grobQuo m f (g i)) : Fin s → MvPolynomial σ k) j * g j =
          grobQuo m f (g i) * g i := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [h2, add_right_comm, ← a1, hp', sub_add_cancel]
    · simp only [Pi.add_apply, add_mul]
      refine (grob_deg_add m _ _).trans (max_le ((a3 j).trans hlt.le) ?_)
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        obtain ⟨b1, b2, -⟩ := grob_quo_mul m hp h1.1 h1.2
        rw [grob_deg_of_ne m b1, b2, grob_deg_of_ne m hp]
      · rw [Pi.single_eq_of_ne hj, zero_mul, grob_deg_zero]
        exact bot_le
  · have hlt : grobDeg m (f - grobLT m f) < grobDeg m f := grob_deg_sub_LT m hp
    obtain ⟨a1, a2, a3, a4⟩ := ih _ hlt _ rfl
    refine ⟨?_, ?_, fun j => (a3 j).trans hlt.le, ?_⟩
    · rw [← add_assoc, ← a1, sub_add_cancel]
    · intro c hc i hi hle
      rcases Finset.mem_union.mp (support_add hc) with h3 | h3
      · exact a2 c h3 i hi hle
      · have h4 : c = m.degree f :=
          Finset.mem_singleton.mp (support_monomial_subset h3)
        exact h ⟨i, (grob_mem_idx m).mpr ⟨hi, h4 ▸ hle⟩⟩
    · refine (grob_deg_add m _ _).trans (max_le (a4.trans hlt.le) ?_)
      rw [grob_deg_of_ne m hp]
      exact grob_deg_monomial_le m _ _

 

@[book "thm:grob-division"]
theorem grob_division (g : Fin s → MvPolynomial σ k) (hg : ∀ i, g i ≠ 0) (f : MvPolynomial σ k) :
    f = ∑ i, (grobDiv m g f).1 i * g i + (grobDiv m g f).2 ∧
      (∀ c ∈ (grobDiv m g f).2.support, ∀ i, ¬m.degree (g i) ≤ c) ∧
        (∀ i, (grobDiv m g f).1 i ≠ 0 →
          m.toSyn (m.degree ((grobDiv m g f).1 i * g i)) ≤ m.toSyn (m.degree f)) ∧
          ((grobDiv m g f).2 ≠ 0 →
            m.toSyn (m.degree (grobDiv m g f).2) ≤ m.toSyn (m.degree f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := grob_div_spec m g f
  have key : ∀ p : MvPolynomial σ k, p ≠ 0 → grobDeg m p ≤ grobDeg m f →
      m.toSyn (m.degree p) ≤ m.toSyn (m.degree f) := by
    intro p hp hle
    have hf : f ≠ 0 := by
      rintro rfl
      rw [grob_deg_zero, le_bot_iff, grob_deg_eq_bot] at hle
      exact hp hle
    rw [grob_deg_of_ne m hp, grob_deg_of_ne m hf] at hle
    exact WithBot.coe_le_coe.mp hle
  exact ⟨h1, fun c hc i => h2 c hc i (hg i),
    fun i hi => key _ (mul_ne_zero hi (hg i)) (h3 i), fun hr => key _ hr h4⟩

 

 

@[book "def:grob-initial-ideal"]
noncomputable def grobIn (I : Ideal (MvPolynomial σ k)) : Ideal (MvPolynomial σ k) :=
  Ideal.span (grobLM m '' {f | f ∈ I ∧ f ≠ 0})

theorem grob_mem_span_LM {G : Set (MvPolynomial σ k)} {p : MvPolynomial σ k} :
    p ∈ Ideal.span (grobLM m '' G) ↔ ∀ c ∈ p.support, ∃ g ∈ G, m.degree g ≤ c := by
  have h : grobLM m '' G = (fun d => monomial d (1 : k)) '' (m.degree '' G) := by
    rw [Set.image_image]
    rfl
  rw [h, mem_ideal_span_monomial_image]
  simp

theorem grob_monomial_mem_span {G : Set (MvPolynomial σ k)} {d : σ →₀ ℕ} :
    monomial d (1 : k) ∈ Ideal.span (grobLM m '' G) ↔ ∃ g ∈ G, m.degree g ≤ d := by
  classical
  rw [grob_mem_span_LM, support_monomial, ite_eq_right one_ne_zero]
  simp

theorem grob_monomial_mem_in {I : Ideal (MvPolynomial σ k)} {d : σ →₀ ℕ} :
    monomial d (1 : k) ∈ grobIn m I ↔ ∃ f ∈ I, f ≠ 0 ∧ m.degree f ≤ d := by
  rw [grobIn, grob_monomial_mem_span]
  simp only [Set.mem_ofPred_eq, and_assoc]

 

@[book "def:grob-basis"]
structure GrobBasis (I : Ideal (MvPolynomial σ k)) (G : Set (MvPolynomial σ k)) : Prop where
  finite : G.Finite
  subset : G ⊆ I
  ne_zero : ∀ g ∈ G, g ≠ 0
  span_eq : Ideal.span (grobLM m '' G) = grobIn m I

variable {m}

theorem GrobBasis.exists_le {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (hG : GrobBasis m I G) {f : MvPolynomial σ k} (hf : f ∈ I) (h0 : f ≠ 0) :
    ∃ g ∈ G, m.degree g ≤ m.degree f := by
  rw [← grob_monomial_mem_span (k := k), hG.span_eq, grob_monomial_mem_in]
  exact ⟨f, hf, h0, le_rfl⟩

theorem grob_basis_of {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (h1 : G.Finite) (h2 : G ⊆ I) (h3 : ∀ g ∈ G, g ≠ 0)
    (h4 : ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, m.degree g ≤ m.degree f) : GrobBasis m I G := by
  refine ⟨h1, h2, h3, le_antisymm (Ideal.span_mono (Set.image_mono ?_)) (Ideal.span_le.mpr ?_)⟩
  · exact fun g hg => ⟨h2 hg, h3 g hg⟩
  · rintro _ ⟨f, ⟨hf, h0⟩, rfl⟩
    exact (grob_monomial_mem_span m).mpr (h4 f hf h0)

 
theorem GrobBasis.rem_spec {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) (f : MvPolynomial σ k) :
    f - grobRem m g f ∈ I ∧
      ∀ c ∈ (grobRem m g f).support, monomial c (1 : k) ∉ grobIn m I := by
  obtain ⟨h1, h2, -, -⟩ := grob_div_spec m g f
  constructor
  · have h3 : f - grobRem m g f = ∑ i, (grobDiv m g f).1 i * g i := by
      rw [grobRem]
      nth_rewrite 1 [h1]
      rw [add_sub_cancel_right]
    rw [h3]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hG.subset ⟨i, rfl⟩)
  · intro c hc hin
    rw [← hG.span_eq, grob_monomial_mem_span] at hin
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hin
    exact h2 c hc i (hG.ne_zero _ ⟨i, rfl⟩) hle

 
theorem grob_rem_unique {I : Ideal (MvPolynomial σ k)} {f r r' : MvPolynomial σ k}
    (h : f - r ∈ I) (hr : ∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I)
    (h' : f - r' ∈ I) (hr' : ∀ c ∈ r'.support, monomial c (1 : k) ∉ grobIn m I) : r = r' := by
  classical
  by_contra hne
  have h0 : r - r' ≠ 0 := sub_ne_zero.mpr hne
  have h1 : r - r' ∈ I := by
    have h2 := I.sub_mem h' h
    rwa [sub_sub_sub_cancel_left] at h2
  have h2 : monomial (m.degree (r - r')) (1 : k) ∈ grobIn m I :=
    (grob_monomial_mem_in m).mpr ⟨_, h1, h0, le_rfl⟩
  rcases Finset.mem_union.mp (support_sub σ r r' (m.degree_mem_support h0)) with h3 | h3
  · exact hr _ h3 h2
  · exact hr' _ h3 h2

theorem GrobBasis.span_range {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) : Ideal.span (Set.range g) = I := by
  refine le_antisymm (Ideal.span_le.mpr hG.subset) fun f hf => ?_
  obtain ⟨h1, h2, -, -⟩ := grob_div_spec m g f
  obtain ⟨h3, h4⟩ := hG.rem_spec f
  have h5 : grobRem m g f = 0 := by
    refine grob_rem_unique h3 h4 (by rwa [sub_zero]) ?_
    simp
  rw [h1]
  change _ + grobRem m g f ∈ _
  rw [h5, add_zero]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

 
theorem grob_exists_range {α : Type*} {G : Set α} (hG : G.Finite) :
    ∃ (s : ℕ) (g : Fin s → α), Set.range g = G := by
  obtain ⟨s, g, -, hg⟩ := hG.fin_param
  exact ⟨s, g, hg⟩

 
theorem grob_minimal_finite [Finite σ] (D : Set (σ →₀ ℕ)) :
    {d | Minimal (· ∈ D) d}.Finite :=
  (setOfPred_minimal_antichain (· ∈ D)).finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE _)

theorem grob_exists_minimal [Finite σ] {D : Set (σ →₀ ℕ)} {d : σ →₀ ℕ} (hd : d ∈ D) :
    ∃ e ≤ d, Minimal (· ∈ D) e :=
  exists_minimal_le_of_wellFoundedLT (· ∈ D) d hd

 

@[book "prop:grob-exists"]
theorem grob_exists [Finite σ] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    (∃ G, GrobBasis m I G) ∧ ∀ G, GrobBasis m I G → Ideal.span G = I := by
  constructor
  · let D : Set (σ →₀ ℕ) := m.degree '' {f | f ∈ I ∧ f ≠ 0}
    have hD : ∀ d, Minimal (· ∈ D) d → ∃ f, (f ∈ I ∧ f ≠ 0) ∧ m.degree f = d :=
      fun d hd => hd.prop
    choose! F hF1 hF2 using hD
    refine ⟨F '' {d | Minimal (· ∈ D) d}, grob_basis_of ((grob_minimal_finite D).image F)
      ?_ ?_ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact (hF1 d hd).1
    · rintro _ ⟨d, hd, rfl⟩
      exact (hF1 d hd).2
    · intro f hf h0
      obtain ⟨e, he, hm⟩ := grob_exists_minimal (D := D) ⟨f, ⟨hf, h0⟩, rfl⟩
      exact ⟨F e, ⟨e, hm, rfl⟩, by rwa [hF2 e hm]⟩
  · intro G hG
    obtain ⟨s, g, rfl⟩ := grob_exists_range hG.finite
    exact hG.span_range

 

@[book "prop:grob-unique-remainder"]
theorem grob_unique_remainder {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)}
    (hG : GrobBasis m I G) (f : MvPolynomial σ k) :
    (∃! r : MvPolynomial σ k, f - r ∈ I ∧
        ∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I) ∧
      ∀ (s : ℕ) (g : Fin s → MvPolynomial σ k), Set.range g = G →
        f - grobRem m g f ∈ I ∧
          (∀ c ∈ (grobRem m g f).support, monomial c (1 : k) ∉ grobIn m I) ∧
          ∀ r : MvPolynomial σ k, f - r ∈ I →
            (∀ c ∈ r.support, monomial c (1 : k) ∉ grobIn m I) → r = grobRem m g f := by
  constructor
  · obtain ⟨s, g, rfl⟩ := grob_exists_range hG.finite
    exact ⟨grobRem m g f, hG.rem_spec f, fun r hr =>
      grob_rem_unique hr.1 hr.2 (hG.rem_spec f).1 (hG.rem_spec f).2⟩
  · rintro s g rfl
    exact ⟨(hG.rem_spec f).1, (hG.rem_spec f).2, fun r h1 h2 =>
      grob_rem_unique h1 h2 (hG.rem_spec f).1 (hG.rem_spec f).2⟩

 

@[book "cor:grob-membership"]
theorem grob_membership {I : Ideal (MvPolynomial σ k)} {g : Fin s → MvPolynomial σ k}
    (hG : GrobBasis m I (Set.range g)) (f f' : MvPolynomial σ k) :
    (f ∈ I ↔ grobRem m g f = 0) ∧ (f - f' ∈ I ↔ grobRem m g f = grobRem m g f') := by
  obtain ⟨a1, a2⟩ := hG.rem_spec f
  obtain ⟨b1, b2⟩ := hG.rem_spec f'
  constructor
  · constructor
    · intro hf
      exact grob_rem_unique a1 a2 (by rwa [sub_zero]) (by simp)
    · intro h
      rwa [h, sub_zero] at a1
  · constructor
    · intro h
      refine grob_rem_unique a1 a2 ?_ b2
      have := I.add_mem h b1
      rwa [sub_add_sub_cancel] at this
    · intro h
      rw [← h] at b1
      have := I.sub_mem a1 b1
      rwa [sub_sub_sub_cancel_right] at this

end Basics

 

section Rep

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

theorem grob_deg_lt_iff {f : MvPolynomial σ k} {d : σ →₀ ℕ} :
    grobDeg m f < (m.toSyn d : WithBot m.syn) ↔
      f = 0 ∨ m.toSyn (m.degree f) < m.toSyn d := by
  by_cases hf : f = 0
  · simp [hf, WithBot.bot_lt_coe]
  · rw [grob_deg_of_ne m hf, WithBot.coe_lt_coe]
    simp [hf]

theorem grob_deg_C_mul_le (c : k) (f : MvPolynomial σ k) :
    grobDeg m (C c * f) ≤ grobDeg m f := by
  rw [grob_deg_mul]
  have h : grobDeg m (C c : MvPolynomial σ k) ≤ 0 := by
    refine (grob_deg_monomial_le m 0 c).trans ?_
    rw [map_zero, WithBot.coe_zero]
  calc grobDeg m (C c : MvPolynomial σ k) + grobDeg m f ≤ 0 + grobDeg m f := add_le_add h le_rfl
    _ = grobDeg m f := zero_add _

theorem grob_deg_mul_lt {a b g : MvPolynomial σ k} (hg : g ≠ 0)
    (h : grobDeg m a < grobDeg m b) : grobDeg m (a * g) < grobDeg m (b * g) := by
  rw [grob_deg_mul, grob_deg_mul]
  exact WithBot.add_lt_add_right ((grob_deg_eq_bot m).not.mpr hg) h

variable {m} in
theorem grob_coeff_of_lt {f : MvPolynomial σ k} {d : σ →₀ ℕ}
    (h : grobDeg m f < (m.toSyn d : WithBot m.syn)) : f.coeff d = 0 := by
  by_contra hd
  exact absurd (grob_coe_le_deg m (mem_support_iff.mpr hd)) (not_le.mpr h)

theorem grob_deg_sum_lt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k)
    {d : WithBot m.syn} (hd : ⊥ < d) (h : ∀ i ∈ s, grobDeg m (f i) < d) :
    grobDeg m (∑ i ∈ s, f i) < d :=
  (grob_deg_sum m s f).trans_lt ((Finset.sup_lt_iff hd).mpr h)

variable {ι : Type*} [Fintype ι]

 
def GrobRep (g : ι → MvPolynomial σ k) (D : Set (WithBot m.syn)) (f : MvPolynomial σ k) : Prop :=
  ∃ h : ι → MvPolynomial σ k, f = ∑ i, h i * g i ∧ ∀ i, grobDeg m (h i * g i) ∈ D

 

def GrobStandard (g : ι → MvPolynomial σ k) (f : MvPolynomial σ k) : Prop :=
  GrobRep m g (Set.Iic (grobDeg m f)) f

variable {m} {g : ι → MvPolynomial σ k} {D : Set (WithBot m.syn)}

theorem GrobRep.zero (hb : ⊥ ∈ D) : GrobRep m g D 0 :=
  ⟨0, by simp, fun i => by simpa using hb⟩

theorem GrobRep.add (hD : IsLowerSet D) {f f' : MvPolynomial σ k} (h : GrobRep m g D f)
    (h' : GrobRep m g D f') : GrobRep m g D (f + f') := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨a + b, ?_, fun i => ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm
  · rw [Pi.add_apply, add_mul]
    rcases max_choice (grobDeg m (a i * g i)) (grobDeg m (b i * g i)) with e | e
    · exact hD ((grob_deg_add m _ _).trans_eq e) (ha i)
    · exact hD ((grob_deg_add m _ _).trans_eq e) (hb i)

theorem GrobRep.sum (hb : ⊥ ∈ D) (hD : IsLowerSet D) {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial σ k) (h : ∀ j ∈ s, GrobRep m g D (F j)) :
    GrobRep m g D (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact GrobRep.zero hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hD
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem GrobRep.single (hb : ⊥ ∈ D) (i : ι) (a : MvPolynomial σ k)
    (h : grobDeg m (a * g i) ∈ D) : GrobRep m g D (a * g i) := by
  classical
  refine ⟨Pi.single i a, ?_, fun j => ?_⟩
  · rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · by_cases hj : j = i
    · subst hj
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, zero_mul, grob_deg_zero]
      exact hb

theorem GrobRep.mul {D' : Set (WithBot m.syn)} (a : MvPolynomial σ k)
    (hD : ∀ d ∈ D, grobDeg m a + d ∈ D') {f : MvPolynomial σ k} (h : GrobRep m g D f) :
    GrobRep m g D' (a * f) := by
  obtain ⟨b, rfl, hb⟩ := h
  refine ⟨fun i => a * b i, ?_, fun i => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · rw [mul_assoc, grob_deg_mul]
    exact hD _ (hb i)

 
theorem GrobRep.map (hb : ⊥ ∈ D) (hD : IsLowerSet D) {κ : Type*} [Fintype κ] (φ : ι → κ)
    {g' : κ → MvPolynomial σ k} (hg : ∀ i, g' (φ i) = g i) {f : MvPolynomial σ k}
    (h : GrobRep m g D f) : GrobRep m g' D f := by
  obtain ⟨a, rfl, ha⟩ := h
  refine GrobRep.sum hb hD _ _ fun i _ => ?_
  rw [← hg i]
  refine GrobRep.single hb (φ i) (a i) ?_
  rw [hg i]
  exact ha i

theorem GrobStandard.neg {f : MvPolynomial σ k} (h : GrobStandard m g f) :
    GrobStandard m g (-f) := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨-a, ?_, fun i => ?_⟩
  · nth_rewrite 1 [h1]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_mul _ _).symm
  · rw [Pi.neg_apply, neg_mul, grob_deg_neg, grob_deg_neg]
    exact h2 i

end Rep

 

section SPoly

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

 

@[book "def:grob-s-polynomial"]
noncomputable def grobS (f g : MvPolynomial σ k) : MvPolynomial σ k :=
  monomial (m.degree f ⊔ m.degree g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
    monomial (m.degree f ⊔ m.degree g - m.degree g) (m.leadingCoeff g)⁻¹ * g

theorem grob_S_neg (f g : MvPolynomial σ k) : grobS m f g = -grobS m g f := by
  rw [grobS, grobS, neg_sub, sup_comm]

theorem grob_S_mem {I : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} (hf : f ∈ I)
    (hg : g ∈ I) : grobS m f g ∈ I :=
  I.sub_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hg)

variable {m}

theorem grob_S_eq {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    grobS m f g = C ((m.leadingCoeff f)⁻¹ * (m.leadingCoeff g)⁻¹) * m.sPolynomial f g := by
  have hf' := m.leadingCoeff_ne_zero_iff.mpr hf
  have hg' := m.leadingCoeff_ne_zero_iff.mpr hg
  rw [m.sPolynomial_def, mul_sub, ← mul_assoc, ← mul_assoc, C_mul_monomial, C_mul_monomial, grobS,
    inv_mul_cancel_right₀ hg', mul_right_comm, inv_mul_cancel₀ hf', one_mul]

 
theorem grob_S_lt {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    grobDeg m (grobS m f g) < (m.toSyn (m.degree f ⊔ m.degree g) : WithBot m.syn) := by
  rw [grob_S_eq hf hg]
  refine (grob_deg_C_mul_le m _ _).trans_lt ((grob_deg_lt_iff m).mpr ?_)
  by_cases h : m.sPolynomial f g = 0
  · exact Or.inl h
  · exact Or.inr (m.degree_sPolynomial_lt_sup_degree h)

 
theorem grob_cancel_sum {ι : Type*} [DecidableEq ι] {δ : σ →₀ ℕ} (J : Finset ι)
    (p : ι → MvPolynomial σ k) (c : ι → k) (hp : ∀ j ∈ J, p j ≠ 0 ∧ m.degree (p j) = δ)
    (h : grobDeg m (∑ j ∈ J, C (c j) * p j) < (m.toSyn δ : WithBot m.syn)) {e : ι} (he : e ∈ J) :
    ∃ b : ι → k, ∑ j ∈ J, C (c j) * p j = ∑ j ∈ J.erase e, C (b j) * grobS m (p j) (p e) := by
  have hlc : ∀ j ∈ J, (p j).coeff δ = m.leadingCoeff (p j) := fun j hj => by
    rw [← (hp j hj).2]
    rfl
  have h1 : ∑ j ∈ J, c j * m.leadingCoeff (p j) = 0 := by
    have h2 := grob_coeff_of_lt h
    rw [coeff_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j hj => by rw [coeff_C_mul, hlc j hj]
  have h3 : ∑ j ∈ J.erase e, c j * m.leadingCoeff (p j) = -(c e * m.leadingCoeff (p e)) := by
    rw [← Finset.add_sum_erase J _ he] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have he' := m.leadingCoeff_ne_zero_iff.mpr (hp e he).1
  refine ⟨fun j => c j * m.leadingCoeff (p j), ?_⟩
  have h4 : ∀ j ∈ J.erase e, C (c j * m.leadingCoeff (p j)) * grobS m (p j) (p e) =
      C (c j) * p j -
        C (c j * m.leadingCoeff (p j)) * (C (m.leadingCoeff (p e))⁻¹ * p e) := by
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    have hj0 := m.leadingCoeff_ne_zero_iff.mpr (hp j hj').1
    rw [grobS, (hp j hj').2, (hp e he).2, sup_idem, tsub_self, mul_sub]
    congr 1
    rw [← mul_assoc]
    change C _ * C _ * _ = _
    rw [← C_mul, mul_inv_cancel_right₀ hj0]
  rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, h3,
    ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel_right₀ he', C_neg, neg_mul, sub_neg_eq_add,
    ← Finset.sum_erase_add J _ he]

theorem grob_S_side {f : MvPolynomial σ k} {u L δ : σ →₀ ℕ} (c : k) (hL : L ≤ δ)
    (hf : m.degree f ≤ L) (hu : u + m.degree f = δ) :
    monomial (δ - δ) c * (monomial u 1 * f) =
      monomial (δ - L) 1 * (monomial (L - m.degree f) c * f) := by
  rw [← mul_assoc, ← mul_assoc, monomial_mul_monomial, monomial_mul_monomial, tsub_self, zero_add,
    mul_one, one_mul, tsub_add_tsub_cancel hL hf, eq_tsub_of_add_eq hu]

 
theorem grob_S_shift {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) {u v δ : σ →₀ ℕ}
    (hu : u + m.degree f = δ) (hv : v + m.degree g = δ) :
    m.degree f ⊔ m.degree g ≤ δ ∧ grobS m (monomial u 1 * f) (monomial v 1 * g) =
      monomial (δ - m.degree f ⊔ m.degree g) 1 * grobS m f g := by
  classical
  have hL : m.degree f ⊔ m.degree g ≤ δ :=
    sup_le (hu ▸ le_add_self) (hv ▸ le_add_self)
  have key : ∀ (w : σ →₀ ℕ) {p : MvPolynomial σ k}, p ≠ 0 → w + m.degree p = δ →
      m.degree (monomial w 1 * p) = δ ∧
        m.leadingCoeff (monomial w 1 * p) = m.leadingCoeff p := by
    intro w p hp hw
    have h1 : (monomial w (1 : k)) ≠ 0 := by simp
    constructor
    · rw [m.degree_mul h1 hp, m.degree_monomial, ite_eq_right one_ne_zero, hw]
    · rw [m.leadingCoeff_mul, m.leadingCoeff_monomial, one_mul]
  refine ⟨hL, ?_⟩
  rw [grobS, (key u hf hu).1, (key u hf hu).2, (key v hg hv).1, (key v hg hv).2, sup_idem,
    grob_S_side _ hL le_sup_left hu, grob_S_side _ hL le_sup_right hv, ← mul_sub]
  rfl

variable (m) in
 

@[book "lem:grob-cancellation"]
theorem grob_cancellation (δ : σ →₀ ℕ) :
    (∀ (e : ℕ) (p : Fin (e + 1) → MvPolynomial σ k) (c : Fin (e + 1) → k),
      (∀ j, p j ≠ 0 ∧ m.degree (p j) = δ) →
      (∑ j, C (c j) * p j = 0 ∨ m.toSyn (m.degree (∑ j, C (c j) * p j)) < m.toSyn δ) →
        (∃ b : Fin e → k, ∑ j, C (c j) * p j =
          ∑ j : Fin e, C (b j) * grobS m (p j.castSucc) (p (Fin.last e))) ∧
        ∀ j : Fin e, grobS m (p j.castSucc) (p (Fin.last e)) = 0 ∨
          m.toSyn (m.degree (grobS m (p j.castSucc) (p (Fin.last e)))) < m.toSyn δ) ∧
    ∀ (f g : MvPolynomial σ k) (u v : σ →₀ ℕ), f ≠ 0 → g ≠ 0 → u + m.degree f = δ →
      v + m.degree g = δ → m.degree f ⊔ m.degree g ≤ δ ∧
        grobS m (monomial u 1 * f) (monomial v 1 * g) =
          monomial (δ - m.degree f ⊔ m.degree g) 1 * grobS m f g := by
  refine ⟨fun e p c hp h => ⟨?_, fun j => ?_⟩, fun f g u v hf hg hu hv => grob_S_shift hf hg hu hv⟩
  · obtain ⟨b, hb⟩ := grob_cancel_sum Finset.univ p c (fun j _ => hp j)
      ((grob_deg_lt_iff m).mpr h) (Finset.mem_univ (Fin.last e))
    refine ⟨fun j => b j.castSucc, hb.trans ?_⟩
    have h1 := Finset.sum_erase_add Finset.univ
      (fun j => C (b j) * grobS m (p j) (p (Fin.last e))) (Finset.mem_univ (Fin.last e))
    rw [Fin.sum_univ_castSucc] at h1
    exact add_right_cancel h1
  · have h1 := grob_S_lt (m := m) (hp j.castSucc).1 (hp (Fin.last e)).1
    rw [(hp j.castSucc).2, (hp (Fin.last e)).2, sup_idem] at h1
    exact (grob_deg_lt_iff m).mp h1

 

 

theorem grob_criterion_aux {ι : Type*} [Fintype ι] {g : ι → MvPolynomial σ k}
    (hg : ∀ i, g i ≠ 0) (H : ∀ i j, i ≠ j → GrobStandard m g (grobS m (g i) (g j)))
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span (Set.range g)) (h0 : f ≠ 0) :
    ∃ i, m.degree (g i) ≤ m.degree f := by
  classical
  let A : Set (WithBot m.syn) := {d | GrobRep m g (Set.Iic d) f}
  have hA : A.Nonempty := by
    obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
    exact ⟨Finset.univ.sup fun i => grobDeg m (h i * g i), h, hh.symm, fun i =>
      Finset.le_sup (f := fun i => grobDeg m (h i * g i)) (Finset.mem_univ i)⟩
  obtain ⟨d, hd, hmin⟩ := wellFounded_lt.has_min A hA
  obtain ⟨h, hh, hle⟩ := hd
  have hle' : ∀ i, grobDeg m (h i * g i) ≤ d := hle
  have hbf : ⊥ < grobDeg m f := bot_lt_iff_ne_bot.mpr ((grob_deg_eq_bot m).not.mpr h0)
  have hfd : grobDeg m f ≤ d := by
    rw [hh]
    exact (grob_deg_sum m _ _).trans (Finset.sup_le fun i _ => hle' i)
  have hbd : ⊥ < d := hbf.trans_le hfd
  have key : ¬GrobRep m g (Set.Iio d) f := by
    rintro ⟨h', e, hl⟩
    refine hmin (Finset.univ.sup fun i => grobDeg m (h' i * g i)) ⟨h', e, fun i =>
      Finset.le_sup (f := fun i => grobDeg m (h' i * g i)) (Finset.mem_univ i)⟩ ?_
    exact (Finset.sup_lt_iff hbd).mpr fun i _ => hl i
  rcases hfd.eq_or_lt with he | hlt
  · by_cases hex : ∃ i, grobDeg m (h i * g i) = d
    · obtain ⟨i, hi⟩ := hex
      have h1 : h i * g i ≠ 0 := by
        intro hz
        rw [hz, grob_deg_zero] at hi
        exact hbd.ne hi
      rw [← he, grob_deg_of_ne m h1, grob_deg_of_ne m h0, WithBot.coe_inj,
        m.toSyn.injective.eq_iff, m.degree_mul (left_ne_zero_of_mul h1) (hg i)] at hi
      exact ⟨i, hi ▸ le_add_self⟩
    · exact absurd ⟨h, hh, fun i => lt_of_le_of_ne (hle' i) fun e => hex ⟨i, e⟩⟩ key
  · exfalso
    apply key
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbd.ne'
    obtain ⟨δ, rfl⟩ := m.toSyn.surjective x
    let J : Finset ι := Finset.univ.filter fun i => grobDeg m (h i * g i) = d
    have hJ : ∀ i, i ∈ J ↔ grobDeg m (h i * g i) = d := fun i => by simp [J]
    let p : ι → MvPolynomial σ k := fun i => monomial (m.degree (h i)) 1 * g i
    have hpJ : ∀ i ∈ J, h i ≠ 0 ∧ m.degree (h i) + m.degree (g i) = δ := by
      intro i hi
      have h1 := (hJ i).mp hi
      have h2 : h i * g i ≠ 0 := by
        intro hz
        rw [hz, grob_deg_zero] at h1
        exact hbd.ne h1
      have h3 := left_ne_zero_of_mul h2
      rw [← hx, grob_deg_of_ne m h2, WithBot.coe_inj, m.toSyn.injective.eq_iff,
        m.degree_mul h3 (hg i)] at h1
      exact ⟨h3, h1⟩
    have hp : ∀ i ∈ J, p i ≠ 0 ∧ m.degree (p i) = δ := by
      intro i hi
      have h1 : (monomial (m.degree (h i)) (1 : k)) ≠ 0 := by simp
      refine ⟨mul_ne_zero h1 (hg i), ?_⟩
      rw [m.degree_mul h1 (hg i), m.degree_monomial, ite_eq_right one_ne_zero, (hpJ i hi).2]
    let R : ι → MvPolynomial σ k := fun i => h i - if i ∈ J then grobLT m (h i) else 0
    have hsplit : f = ∑ i ∈ J, C (m.leadingCoeff (h i)) * p i + ∑ i, R i * g i := by
      have h1 : ∑ i ∈ J, C (m.leadingCoeff (h i)) * p i =
          ∑ i, (if i ∈ J then grobLT m (h i) else 0) * g i := by
        rw [← Finset.sum_subset (Finset.subset_univ J)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_left hi, grobLT, ← mul_assoc, C_mul_monomial, mul_one]
        · intro i _ hi
          rw [ite_eq_right hi, zero_mul]
      rw [h1, ← Finset.sum_add_distrib, hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul, add_sub_cancel]
    have hR : ∀ i, grobDeg m (R i * g i) < d := by
      intro i
      by_cases hi : i ∈ J
      · have h1 : R i = h i - grobLT m (h i) := by simp only [R, ite_eq_left hi]
        rw [h1, ← (hJ i).mp hi]
        exact grob_deg_mul_lt m (hg i) (grob_deg_sub_LT m (hpJ i hi).1)
      · have h1 : R i = h i := by simp only [R, ite_eq_right hi, sub_zero]
        rw [h1]
        exact lt_of_le_of_ne (hle' i) fun e => hi ((hJ i).mpr e)
    have hsum : grobDeg m (∑ i ∈ J, C (m.leadingCoeff (h i)) * p i) < d := by
      rw [eq_sub_of_add_eq hsplit.symm]
      exact (grob_deg_sub m _ _).trans_lt
        (max_lt hlt (grob_deg_sum_lt m _ _ hbd fun i _ => hR i))
    rw [hsplit]
    refine GrobRep.add (IsLowerSet.Iio d) ?_ ⟨R, rfl, hR⟩
    rcases J.eq_empty_or_nonempty with hJe | ⟨e, he⟩
    · rw [hJe, Finset.sum_empty]
      exact GrobRep.zero hbd
    · rw [← hx] at hsum
      obtain ⟨b, hb⟩ := grob_cancel_sum J p _ hp hsum he
      rw [hb]
      refine GrobRep.sum hbd (IsLowerSet.Iio d) _ _ fun j hj => ?_
      have hj' := Finset.mem_of_mem_erase hj
      have h1 := (grob_S_shift (hg j) (hg e) (hpJ j hj').2 (hpJ e he).2).2
      have h2 := grob_S_lt (m := m) (hp j hj').1 (hp e he).1
      rw [(hp j hj').2, (hp e he).2, sup_idem, hx] at h2
      change GrobRep m g _ (C (b j) * grobS m (monomial (m.degree (h j)) 1 * g j)
        (monomial (m.degree (h e)) 1 * g e))
      change grobDeg m (grobS m (monomial (m.degree (h j)) 1 * g j)
        (monomial (m.degree (h e)) 1 * g e)) < d at h2
      rw [h1] at h2 ⊢
      rw [← mul_assoc]
      refine GrobRep.mul _ (fun x hx' => ?_) (H j e (Finset.ne_of_mem_erase hj))
      have hx'' : x ≤ grobDeg m (grobS m (g j) (g e)) := hx'
      refine lt_of_le_of_lt (add_le_add le_rfl hx'') ?_
      rw [← grob_deg_mul, mul_assoc]
      exact (grob_deg_C_mul_le m _ _).trans_lt h2

theorem grob_basis_of_standard {ι : Type*} [Fintype ι] {g : ι → MvPolynomial σ k}
    (hg : ∀ i, g i ≠ 0) (H : ∀ i j, i ≠ j → GrobStandard m g (grobS m (g i) (g j))) :
    GrobBasis m (Ideal.span (Set.range g)) (Set.range g) := by
  classical
  refine grob_basis_of (Set.finite_range g) Ideal.subset_span ?_ fun f hf h0 => ?_
  · rintro _ ⟨i, rfl⟩
    exact hg i
  · obtain ⟨i, hi⟩ := grob_criterion_aux hg H hf h0
    exact ⟨g i, ⟨i, rfl⟩, hi⟩

theorem grob_basis_of_standard_lt {s : ℕ} {g : Fin s → MvPolynomial σ k} (hg : ∀ i, g i ≠ 0)
    (H : ∀ i j, i < j → GrobStandard m g (grobS m (g i) (g j))) :
    GrobBasis m (Ideal.span (Set.range g)) (Set.range g) := by
  refine grob_basis_of_standard hg fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · rw [grob_S_neg]
    exact (H j i h).neg

 
theorem grob_standard_of_rem {s : ℕ} {g : Fin s → MvPolynomial σ k} {f : MvPolynomial σ k}
    (h : grobRem m g f = 0) : GrobStandard m g f := by
  obtain ⟨h1, -, h3, -⟩ := grob_div_spec m g f
  change (grobDiv m g f).2 = 0 at h
  refine ⟨(grobDiv m g f).1, ?_, h3⟩
  rwa [h, add_zero] at h1

variable (m) in
 

@[book "thm:grob-criterion"]
theorem grob_criterion {s : ℕ} (g : Fin s → MvPolynomial σ k) (hg : ∀ i, g i ≠ 0) :
    List.TFAE [GrobBasis m (Ideal.span (Set.range g)) (Set.range g),
      ∀ i j, i < j → grobRem m g (grobS m (g i) (g j)) = 0,
      ∀ i j, i < j → GrobStandard m g (grobS m (g i) (g j))] := by
  tfae_have 1 → 2 := fun h i j _ =>
    (grob_membership h _ 0).1.mp
      (grob_S_mem m (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩))
  tfae_have 2 → 3 := fun h i j hij => grob_standard_of_rem (h i j hij)
  tfae_have 3 → 1 := grob_basis_of_standard_lt hg
  tfae_finish

 

 

structure GrobState (σ : Type u) (k : Type v) [Field k] where
   
  list : List (MvPolynomial σ k)
   
  pairs : Finset (ℕ × ℕ)

variable (m) in
 
noncomputable def grobPairRem (G : List (MvPolynomial σ k)) (p : ℕ × ℕ) : MvPolynomial σ k :=
  grobRem m G.get (grobS m (G.getD p.1 0) (G.getD p.2 0))

variable (m) in
 

inductive GrobStep : GrobState σ k → GrobState σ k → Prop
  | drop (G : List (MvPolynomial σ k)) (B : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ B)
      (h : grobPairRem m G p = 0) : GrobStep ⟨G, B⟩ ⟨G, B.erase p⟩
  | append (G : List (MvPolynomial σ k)) (B : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ B)
      (h : grobPairRem m G p ≠ 0) :
      GrobStep ⟨G, B⟩ ⟨G ++ [grobPairRem m G p],
        B.erase p ∪ (Finset.range G.length).image fun i => (i, G.length)⟩

open Classical in
 
noncomputable def grobStart (F : List (MvPolynomial σ k)) : GrobState σ k where
  list := F.filter fun f => f ≠ 0
  pairs := (Finset.range (F.filter fun f => f ≠ 0).length ×ˢ
    Finset.range (F.filter fun f => f ≠ 0).length).filter fun p => p.1 < p.2

variable (m) in
 
noncomputable def grobLead (T : GrobState σ k) : Ideal (MvPolynomial σ k) :=
  Ideal.span (grobLM m '' {g | g ∈ T.list ∧ g ≠ 0})

theorem grob_step_lead {T T' : GrobState σ k} (h : GrobStep m T T') :
    grobLead m T < grobLead m T' ∨
      grobLead m T = grobLead m T' ∧ T'.pairs.card < T.pairs.card := by
  cases h with
  | drop G B p hp h => exact Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hp⟩
  | append G B p hp h =>
    left
    have h1 : grobLead m ⟨G, B⟩ ≤ grobLead m ⟨G ++ [grobPairRem m G p],
        B.erase p ∪ (Finset.range G.length).image fun i => (i, G.length)⟩ :=
      Ideal.span_mono (Set.image_mono fun g hg => ⟨List.mem_append_left _ hg.1, hg.2⟩)
    refine lt_of_le_of_ne h1 fun he => ?_
    have h2 : grobLM m (grobPairRem m G p) ∈ grobLead m ⟨G, B⟩ := by
      rw [he]
      exact Ideal.subset_span ⟨_, ⟨List.mem_append_right _ (List.mem_singleton_self _), h⟩, rfl⟩
    obtain ⟨g, ⟨hg, hg0⟩, hle⟩ := (grob_monomial_mem_span m).mp h2
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact (grob_div_spec m G.get _).2.1 _ (m.degree_mem_support h) i hg0 hle

 
theorem grob_no_run [Finite σ] (S : ℕ → GrobState σ k) :
    ¬∀ n, GrobStep m (S n) (S (n + 1)) := by
  intro hS
  have hN : WellFoundedGT (Ideal (MvPolynomial σ k)) :=
    isNoetherian_iff.mp (inferInstanceAs (IsNoetherianRing (MvPolynomial σ k)))
  have hw : WellFounded (Prod.Lex (fun a b : Ideal (MvPolynomial σ k) => b < a)
      (fun a b : ℕ => a < b)) := WellFounded.prod_lex wellFounded_gt wellFounded_lt
  refine (wellFounded_iff_isEmpty_descending_chain.mp hw).false
    ⟨fun n => (grobLead m (S n), (S n).pairs.card), fun n => ?_⟩
  rcases grob_step_lead (hS n) with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · change Prod.Lex _ _ (grobLead m (S (n + 1)), _) (grobLead m (S n), _)
    rw [h1]
    exact Prod.Lex.right _ h2

variable (m) in
 

structure GrobInv (I : Ideal (MvPolynomial σ k)) (T : GrobState σ k) : Prop where
  ne_zero : ∀ g ∈ T.list, g ≠ 0
  span_eq : Ideal.span {g | g ∈ T.list} = I
  standard : ∀ i j, i < j → j < T.list.length → (i, j) ∈ T.pairs ∨
    GrobStandard m T.list.get (grobS m (T.list.getD i 0) (T.list.getD j 0))

theorem grob_inv_start (F : List (MvPolynomial σ k)) :
    GrobInv m (Ideal.span {f | f ∈ F}) (grobStart F) := by
  classical
  refine ⟨fun g hg => ?_, le_antisymm (Ideal.span_mono fun g hg => ?_)
    (Ideal.span_le.mpr fun g hg => ?_), fun i j hij hj => Or.inl ?_⟩
  · simpa using (List.mem_filter.mp hg).2
  · exact (List.mem_filter.mp hg).1
  · by_cases h : g = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span (List.mem_filter.mpr ⟨hg, by simpa using h⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hij.trans hj), Finset.mem_range.mpr hj⟩, hij⟩

theorem grob_getD_mem {I : Ideal (MvPolynomial σ k)} {G : List (MvPolynomial σ k)}
    (h : ∀ g ∈ G, g ∈ I) (i : ℕ) : G.getD i 0 ∈ I := by
  by_cases hi : i < G.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact I.zero_mem

 
theorem grob_rep_append {D : Set (WithBot m.syn)} (hb : ⊥ ∈ D) (hD : IsLowerSet D)
    {G : List (MvPolynomial σ k)} (r : MvPolynomial σ k) {f : MvPolynomial σ k}
    (h : GrobRep m G.get D f) : GrobRep m (G ++ [r]).get D f := by
  refine h.map hb hD (Fin.castLE (by simp)) fun i => ?_
  simp

theorem grob_inv_step {I : Ideal (MvPolynomial σ k)} {T T' : GrobState σ k}
    (h : GrobStep m T T') (hT : GrobInv m I T) : GrobInv m I T' := by
  obtain ⟨h1, h2, h3⟩ := hT
  cases h with
  | drop G B p hp h =>
    refine ⟨h1, h2, fun i j hij hj => ?_⟩
    by_cases hpe : (i, j) = p
    · subst hpe
      exact Or.inr (grob_standard_of_rem h)
    · exact (h3 i j hij hj).imp_left fun h4 => Finset.mem_erase.mpr ⟨hpe, h4⟩
  | append G B p hp h =>
    set r := grobPairRem m G p with hr
    set S := grobS m (G.getD p.1 0) (G.getD p.2 0) with hS
    obtain ⟨a1, -, a3, a4⟩ := grob_div_spec m G.get S
    change S = _ + r at a1
    have hGI : ∀ g ∈ G, g ∈ I := fun g hg => h2 ▸ Ideal.subset_span hg
    have hrI : r ∈ I := by
      rw [← sub_eq_iff_eq_add'.mpr a1]
      exact I.sub_mem (grob_S_mem m (grob_getD_mem hGI _) (grob_getD_mem hGI _))
        (I.sum_mem fun i _ => I.mul_mem_left _ (hGI _ (G.get_mem i)))
    have hstd : GrobStandard m (G ++ [r]).get S := by
      have h4 : GrobRep m G.get (Set.Iic (grobDeg m S))
          (∑ i, (grobDiv m G.get S).1 i * G.get i) := ⟨_, rfl, a3⟩
      have h5 : GrobRep m (G ++ [r]).get (Set.Iic (grobDeg m S)) r := by
        have h6 : (G ++ [r]).get ⟨G.length, by simp⟩ = r := by simp
        have h7 := GrobRep.single (m := m) (g := (G ++ [r]).get)
          (D := Set.Iic (grobDeg m S)) (Set.mem_Iic.mpr bot_le) ⟨G.length, by simp⟩ 1 (by
            rw [h6, one_mul]
            exact a4)
        rwa [h6, one_mul] at h7
      have h8 := (grob_rep_append (Set.mem_Iic.mpr bot_le) (IsLowerSet.Iic _) r h4).add
        (IsLowerSet.Iic _) h5
      rw [← a1] at h8
      exact h8
    refine ⟨fun g hg => ?_, le_antisymm (Ideal.span_le.mpr fun g hg => ?_) ?_,
      fun i j hij hj => ?_⟩
    · rcases List.mem_append.mp hg with h4 | h4
      · exact h1 g h4
      · rw [List.mem_singleton.mp h4]
        exact h
    · rcases List.mem_append.mp hg with h4 | h4
      · exact hGI g h4
      · rw [List.mem_singleton.mp h4]
        exact hrI
    · rw [← h2]
      exact Ideal.span_mono fun g hg => List.mem_append_left _ hg
    · change j < (G ++ [r]).length at hj
      rw [List.length_append, List.length_singleton] at hj
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj' | rfl
      · change (i, j) ∈ _ ∨ GrobStandard m (G ++ [r]).get
          (grobS m ((G ++ [r]).getD i 0) ((G ++ [r]).getD j 0))
        rw [List.getD_append _ _ _ _ (hij.trans hj'), List.getD_append _ _ _ _ hj']
        by_cases hpe : (i, j) = p
        · subst hpe
          exact Or.inr hstd
        · exact (h3 i j hij hj').imp
            (fun h4 => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpe, h4⟩))
            (fun h4 => grob_rep_append (Set.mem_Iic.mpr bot_le) (IsLowerSet.Iic _) r h4)
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩))

theorem GrobInv.basis {I : Ideal (MvPolynomial σ k)} {T : GrobState σ k} (hT : GrobInv m I T)
    (h : T.pairs = ∅) : GrobBasis m I {g | g ∈ T.list} := by
  have h1 : Set.range T.list.get = {g | g ∈ T.list} := Set.range_list_get _
  have h2 : GrobBasis m (Ideal.span (Set.range T.list.get)) (Set.range T.list.get) := by
    refine grob_basis_of_standard_lt (fun i => hT.ne_zero _ (T.list.get_mem i)) fun i j hij => ?_
    have h3 := hT.standard i j hij j.2
    rw [h, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h3
    exact h3.resolve_left (Finset.notMem_empty _)
  rwa [h1, hT.span_eq] at h2

variable (m) in
 

@[book "thm:grob-algorithm"]
theorem grob_algorithm [Finite σ] (F : List (MvPolynomial σ k)) :
    (¬∃ S : ℕ → GrobState σ k, S 0 = grobStart F ∧ ∀ n, GrobStep m (S n) (S (n + 1))) ∧
      ∀ T, Relation.ReflTransGen (GrobStep m) (grobStart F) T →
        (T.pairs.Nonempty → ∃ T', GrobStep m T T') ∧
          (T.pairs = ∅ → GrobBasis m (Ideal.span {f | f ∈ F}) {g | g ∈ T.list}) := by
  refine ⟨fun ⟨S, _, hS⟩ => grob_no_run S hS, fun T hT => ⟨fun ⟨p, hp⟩ => ?_, fun h => ?_⟩⟩
  · by_cases h : grobPairRem m T.list p = 0
    · exact ⟨_, GrobStep.drop T.list T.pairs p hp h⟩
    · exact ⟨_, GrobStep.append T.list T.pairs p hp h⟩
  · refine GrobInv.basis ?_ h
    clear h
    induction hT with
    | refl => exact grob_inv_start F
    | tail _ h ih => exact grob_inv_step h ih

 

variable (m) in
 

@[book "def:grob-reduced"]
structure GrobReduced (I : Ideal (MvPolynomial σ k)) (G : Set (MvPolynomial σ k)) : Prop where
  basis : GrobBasis m I G
  monic : ∀ g ∈ G, m.leadingCoeff g = 1
  reduced : ∀ g ∈ G, ∀ g' ∈ G, g' ≠ g → ∀ c ∈ g.support, ¬m.degree g' ≤ c

theorem GrobReduced.subset_of {I : Ideal (MvPolynomial σ k)} {G G' : Set (MvPolynomial σ k)}
    (h : GrobReduced m I G) (h' : GrobReduced m I G') : G ⊆ G' := by
  classical
  intro g hg
  have hg0 := h.basis.ne_zero g hg
  obtain ⟨g', hg', hle⟩ := h'.basis.exists_le (h.basis.subset hg) hg0
  have hg0' := h'.basis.ne_zero g' hg'
  obtain ⟨g'', hg'', hle'⟩ := h.basis.exists_le (h'.basis.subset hg') hg0'
  have h1 : g'' = g := by
    by_contra hne
    exact h.reduced g hg g'' hg'' hne _ (m.degree_mem_support hg0) (hle'.trans hle)
  rw [h1] at hle'
  have hdeg : m.degree g' = m.degree g := le_antisymm hle hle'
  suffices h2 : g - g' = 0 by
    rw [sub_eq_zero.mp h2]
    exact hg'
  by_contra hne
  have hlt : grobDeg m (g - g') < grobDeg m g :=
    grob_deg_sub_lt m hg0 hg0' hdeg (by rw [h.monic g hg, h'.monic g' hg'])
  have hlt' : m.toSyn (m.degree (g - g')) < m.toSyn (m.degree g) := by
    rwa [grob_deg_of_ne m hne, grob_deg_of_ne m hg0, WithBot.coe_lt_coe] at hlt
  have hI : g - g' ∈ I := I.sub_mem (h.basis.subset hg) (h'.basis.subset hg')
  rcases Finset.mem_union.mp (support_sub σ g g' (m.degree_mem_support hne)) with hc | hc
  · obtain ⟨a, ha, hale⟩ := h.basis.exists_le hI hne
    by_cases hag : a = g
    · rw [hag] at hale
      exact absurd (m.toSyn_monotone hale) (not_le.mpr hlt')
    · exact h.reduced g hg a ha hag _ hc hale
  · obtain ⟨a, ha, hale⟩ := h'.basis.exists_le hI hne
    by_cases hag : a = g'
    · rw [hag, hdeg] at hale
      exact absurd (m.toSyn_monotone hale) (not_le.mpr hlt')
    · exact h'.reduced g' hg' a ha hag _ hc hale

theorem grob_reduced_exists [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    ∃ G, GrobReduced m I G := by
  classical
  obtain ⟨G₀, hG₀⟩ := (grob_exists m I).1
  have hrem := fun d : σ →₀ ℕ => (grob_unique_remainder hG₀ (monomial d (1 : k))).1.exists
  choose r hr1 hr2 using hrem
  let D : Set (σ →₀ ℕ) := {d | monomial d (1 : k) ∈ grobIn m I}
  have hup : ∀ d ∈ D, ∀ e, d ≤ e → e ∈ D := by
    intro d hd e hde
    obtain ⟨f, hf, h0, hle⟩ := (grob_monomial_mem_in m).mp hd
    exact (grob_monomial_mem_in m).mpr ⟨f, hf, h0, hle.trans hde⟩
  let F : (σ →₀ ℕ) → MvPolynomial σ k := fun d => monomial d 1 - r d
  have hcoeff : ∀ d ∈ D, (F d).coeff d = 1 := by
    intro d hd
    have h1 : (r d).coeff d = 0 := by
      by_contra h
      exact hr2 d d (mem_support_iff.mpr h) hd
    simp only [F, coeff_sub, h1, sub_zero, coeff_monomial, ite_true]
  have hsupp : ∀ d, ∀ c ∈ (F d).support, c = d ∨ c ∉ D := by
    intro d c hc
    rcases Finset.mem_union.mp (support_sub σ _ _ hc) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (support_monomial_subset h))
    · exact Or.inr (hr2 d c h)
  have hF0 : ∀ d ∈ D, F d ≠ 0 := by
    intro d hd h
    have h1 := hcoeff d hd
    rw [h] at h1
    exact zero_ne_one h1
  have hdeg : ∀ d ∈ D, m.degree (F d) = d := by
    intro d hd
    refine (hsupp d _ (m.degree_mem_support (hF0 d hd))).resolve_right (not_not.mpr ?_)
    exact (grob_monomial_mem_in m).mpr ⟨F d, hr1 d, hF0 d hd, le_rfl⟩
  refine ⟨F '' {d | Minimal (· ∈ D) d}, grob_basis_of ((grob_minimal_finite D).image F)
    ?_ ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact hr1 d
  · rintro _ ⟨d, hd, rfl⟩
    exact hF0 d hd.prop
  · intro f hf h0
    obtain ⟨e, he, hm⟩ := grob_exists_minimal (D := D) (d := m.degree f)
      ((grob_monomial_mem_in m).mpr ⟨f, hf, h0, le_rfl⟩)
    exact ⟨F e, ⟨e, hm, rfl⟩, by rwa [hdeg e hm.prop]⟩
  · rintro _ ⟨d, hd, rfl⟩
    change (F d).coeff (m.degree (F d)) = 1
    rw [hdeg d hd.prop, hcoeff d hd.prop]
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ hne c hc hle
    rw [hdeg e he.prop] at hle
    rcases hsupp d c hc with rfl | h
    · exact hne (congrArg F (hd.eq_of_le he.prop hle))
    · exact h (hup e he.prop c hle)

variable (m) in
 

@[book "thm:grob-reduced"]
theorem grob_reduced [Finite σ] (I : Ideal (MvPolynomial σ k)) : ∃! G, GrobReduced m I G := by
  obtain ⟨G, hG⟩ := grob_reduced_exists (m := m) I
  exact ⟨G, hG, fun G' hG' => (hG'.subset_of hG).antisymm (hG.subset_of hG')⟩

end SPoly

 

section Elim

variable {k : Type v} [Field k] {l r : ℕ}

 

@[book "def:grob-elimination-ideal"]
noncomputable def grobElim (l : ℕ) {r : ℕ} (I : Ideal (MvPolynomial (Fin (l + r)) k)) :
    Ideal (MvPolynomial (Fin r) k) :=
  I.comap (rename (R := k) (Fin.natAdd l : Fin r → Fin (l + r)))

theorem grob_mem_elim {I : Ideal (MvPolynomial (Fin (l + r)) k)} {f : MvPolynomial (Fin r) k} :
    f ∈ grobElim l I ↔ rename (Fin.natAdd l) f ∈ I :=
  Iff.rfl

theorem grob_natAdd_injective : Function.Injective (Fin.natAdd l : Fin r → Fin (l + r)) :=
  Fin.natAdd_injective r l

theorem grob_mem_range_natAdd {v : Fin (l + r)} :
    v ∈ Set.range (Fin.natAdd l : Fin r → Fin (l + r)) ↔ l ≤ (v : ℕ) := by
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    exact ⟨⟨v - l, by omega⟩, Fin.ext (by simp; omega)⟩

 
theorem grob_lex_strictMono : StrictMono fun a : Lex (Fin r →₀ ℕ) =>
    toLex (Finsupp.mapDomain (Fin.natAdd l : Fin r → Fin (l + r)) (ofLex a)) := by
  intro a b h
  obtain ⟨i, h1, h2⟩ := Finsupp.Lex.lt_iff.mp h
  refine Finsupp.Lex.lt_iff.mpr ⟨Fin.natAdd l i, fun j hj => ?_, ?_⟩
  · simp only [ofLex_toLex]
    by_cases hr : j ∈ Set.range (Fin.natAdd l : Fin r → Fin (l + r))
    · obtain ⟨j', rfl⟩ := hr
      rw [Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
        Finsupp.mapDomain_apply_of_injective grob_natAdd_injective]
      exact h1 j' ((Fin.natAdd_lt_natAdd_iff l).mp hj)
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hr, Finsupp.mapDomain_of_notMem_range _ _ hr]
  · simp only [ofLex_toLex]
    rw [Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
      Finsupp.mapDomain_apply_of_injective grob_natAdd_injective]
    exact h2

theorem grob_lex_degree_rename (f : MvPolynomial (Fin r) k) :
    MonomialOrder.lex.degree (rename (Fin.natAdd l : Fin r → Fin (l + r)) f) =
      Finsupp.mapDomain (Fin.natAdd l) (MonomialOrder.lex.degree f) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  apply MonomialOrder.lex.toSyn.injective
  apply le_antisymm
  · refine MonomialOrder.lex.degree_le_iff.mpr fun c hc => ?_
    rw [support_rename_of_injective grob_natAdd_injective] at hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact grob_lex_strictMono.monotone (MonomialOrder.lex.le_degree hd)
  · refine MonomialOrder.lex.le_degree ?_
    rw [support_rename_of_injective grob_natAdd_injective]
    exact Finset.mem_image_of_mem _ (MonomialOrder.lex.degree_mem_support hf)

 

theorem grob_lex_late {g : MvPolynomial (Fin (l + r)) k}
    (h : ∀ v : Fin (l + r), (v : ℕ) < l → MonomialOrder.lex.degree g v = 0) :
    ∃ q : MvPolynomial (Fin r) k, rename (Fin.natAdd l) q = g := by
  classical
  refine exists_rename_eq_of_vars_subset_range g _ grob_natAdd_injective fun v hv => ?_
  rw [grob_mem_range_natAdd]
  by_contra hlt
  obtain ⟨c, hc, hvc⟩ := (mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
  have hne : c.support.Nonempty := ⟨v, hvc⟩
  set i := c.support.min' hne with hi
  have hil : (i : ℕ) < l := lt_of_le_of_lt (c.support.min'_le v hvc) (not_le.mp hlt)
  have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp (c.support.min'_mem hne)
  have h1 : toLex (MonomialOrder.lex.degree g) < toLex c := by
    refine Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj => ?_, ?_⟩
    · simp only [ofLex_toLex]
      rw [h j (lt_trans hj hil)]
      by_contra h2
      exact absurd (c.support.min'_le j (Finsupp.mem_support_iff.mpr (Ne.symm h2)))
        (not_le.mpr hj)
    · simp only [ofLex_toLex]
      rw [h i hil]
      exact Nat.pos_of_ne_zero hci
  exact absurd (MonomialOrder.lex.le_degree hc) (not_le.mpr h1)

 

@[book "thm:grob-elimination"]
theorem grob_elimination (I : Ideal (MvPolynomial (Fin (l + r)) k))
    (G : Set (MvPolynomial (Fin (l + r)) k)) :
    (GrobBasis MonomialOrder.lex I G →
      GrobBasis MonomialOrder.lex (grobElim l I)
        (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G)) ∧
      (GrobReduced MonomialOrder.lex I G →
        GrobReduced MonomialOrder.lex (grobElim l I)
          (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G)) := by
  classical
  have hinj := rename_injective (R := k) _ (grob_natAdd_injective (l := l) (r := r))
  have key : GrobBasis MonomialOrder.lex I G →
      GrobBasis MonomialOrder.lex (grobElim l I)
        (rename (Fin.natAdd l : Fin r → Fin (l + r)) ⁻¹' G) := by
    intro hG
    refine grob_basis_of (hG.finite.preimage hinj.injOn) (fun g hg => hG.subset hg) ?_ ?_
    · rintro g hg rfl
      exact hG.ne_zero _ hg (map_zero _)
    · intro f hf h0
      obtain ⟨g, hg, hle⟩ := hG.exists_le hf ((map_ne_zero_iff _ hinj).mpr h0)
      rw [grob_lex_degree_rename] at hle
      obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial (Fin r) k, rename (Fin.natAdd l) q = g := by
        refine grob_lex_late fun v hv => ?_
        have h1 := hle v
        rw [Finsupp.mapDomain_of_notMem_range _ _
          (fun h => absurd (grob_mem_range_natAdd.mp h) (not_le.mpr hv))] at h1
        exact Nat.le_zero.mp h1
      refine ⟨q, hg, fun i => ?_⟩
      have h1 := hle (Fin.natAdd l i)
      rwa [grob_lex_degree_rename, Finsupp.mapDomain_apply_of_injective grob_natAdd_injective,
        Finsupp.mapDomain_apply_of_injective grob_natAdd_injective] at h1
  refine ⟨key, fun hG => ⟨key hG.basis, fun g hg => ?_, fun g hg g' hg' hne c hc hle => ?_⟩⟩
  · have h1 := hG.monic _ hg
    rw [MonomialOrder.leadingCoeff, grob_lex_degree_rename,
      coeff_rename_mapDomain _ grob_natAdd_injective] at h1
    exact h1
  · refine hG.reduced _ hg _ hg' (fun h => hne (hinj h))
      (Finsupp.mapDomain (Fin.natAdd l) c) ?_ ?_
    · rw [support_rename_of_injective grob_natAdd_injective]
      exact Finset.mem_image_of_mem _ hc
    · rw [grob_lex_degree_rename]
      exact Finsupp.mapDomain_mono hle

end Elim

 

section Standard

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder σ)

 

@[book "def:grob-standard-monomial"]
def grobStd (I : Ideal (MvPolynomial σ k)) : Set (σ →₀ ℕ) :=
  {d | monomial d (1 : k) ∉ grobIn m I}

 
noncomputable def grobClass (I : Ideal (MvPolynomial σ k)) (D : Set (σ →₀ ℕ)) :
    restrictSupport k D →ₗ[k] MvPolynomial σ k ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (restrictSupport k D).subtype

theorem grob_class_injective (I : Ideal (MvPolynomial σ k)) {D : Set (σ →₀ ℕ)}
    (hD : D ⊆ grobStd m I) : Function.Injective (grobClass I D) := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
  have h1 : (r : MvPolynomial σ k) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
  have h2 : ∀ c ∈ (r : MvPolynomial σ k).support, monomial c (1 : k) ∉ grobIn m I :=
    fun c hc => hD ((mem_restrictSupport_iff k).mp r.2 hc)
  exact Subtype.ext (grob_rem_unique (f := (r : MvPolynomial σ k)) (by simp) h2
    (by simpa using h1) (by simp))

 
theorem grob_exists_std [Finite σ] (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    ∃ r : MvPolynomial σ k, f - r ∈ I ∧ r ∈ restrictSupport k (grobStd m I) := by
  obtain ⟨G, hG⟩ := (grob_exists m I).1
  obtain ⟨r, h1, h2⟩ := (grob_unique_remainder hG f).1.exists
  exact ⟨r, h1, (mem_restrictSupport_iff k).mpr fun c hc => h2 c hc⟩

theorem grob_class_surjective [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    Function.Surjective (grobClass I (grobStd m I)) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, h1, h2⟩ := grob_exists_std m I f
  exact ⟨⟨r, h2⟩, (Ideal.Quotient.eq.mpr h1).symm⟩

theorem grob_basisRestrictSupport_apply (D : Set (σ →₀ ℕ)) (d : D) :
    (basisRestrictSupport k D d : MvPolynomial σ k) = monomial d.1 1 := by
  have h : basisRestrictSupport k D d =
      ⟨monomial d.1 1, (monomial_mem_restrictSupport k).mpr (Or.inl d.2)⟩ := by
    apply (basisRestrictSupport k D).repr.injective
    rw [Module.Basis.repr_self]
    ext e
    change _ = (monomial d.1 (1 : k)).coeff e.1
    classical
    rw [coeff_monomial, Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  rw [h]

 
noncomputable def grobPart (I : Ideal (MvPolynomial σ k)) (d : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (homogeneousSubmodule σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap

 

noncomputable def grobHilb (I : Ideal (MvPolynomial σ k)) (d : ℕ) : ℕ :=
  Module.finrank k (grobPart I d)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem grob_hilb_eq [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (d : ℕ) :
    grobHilb I d = {c | c ∈ grobStd m I ∧ c.degree = d}.ncard := by
  set D : Set (σ →₀ ℕ) := {c | c ∈ grobStd m I ∧ c.degree = d} with hD
  have hinj := grob_class_injective m I (D := D) fun c hc => hc.1
  have h1 : grobPart I d = LinearMap.range (grobClass I D) := by
    rw [grobPart, grobClass, LinearMap.range_comp, Submodule.range_subtype]
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨r, hr1, hr2⟩ := grob_exists_std m I f
      refine ⟨homogeneousComponent d r, (mem_restrictSupport_iff k).mpr fun c hc => ?_, ?_⟩
      · rw [Finset.mem_coe, mem_support_iff, coeff_homogeneousComponent] at hc
        split_ifs at hc with hcd
        · exact ⟨(mem_restrictSupport_iff k).mp hr2 (mem_support_iff.mpr hc), hcd⟩
        · exact absurd rfl hc
      · have h2 := homogeneousComponent_mem_of_mem hI hr1 d
        rw [map_sub, homogeneousComponent_of_mem hf, ite_eq_left rfl] at h2
        exact (Ideal.Quotient.eq.mpr h2).symm
    · refine Submodule.map_mono fun f hf => ?_
      rw [mem_homogeneousSubmodule]
      intro c hc
      have h2 : c.degree = d := ((mem_restrictSupport_iff k).mp hf (mem_support_iff.mpr hc)).2
      rwa [Finsupp.degree_eq_weight_one] at h2
  rw [grobHilb, h1, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport k D)]
  rfl

theorem grob_std_in (I : Ideal (MvPolynomial σ k)) : grobStd m (grobIn m I) = grobStd m I := by
  classical
  ext d
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, h0, hle⟩ := (grob_monomial_mem_in m).mp h
    obtain ⟨g, hg, hle'⟩ := (grob_mem_span_LM m).mp hf _ (m.degree_mem_support h0)
    exact (grob_monomial_mem_in m).mpr ⟨g, hg.1, hg.2, hle'.trans hle⟩
  · refine (grob_monomial_mem_in m).mpr ⟨_, h, ?_, ?_⟩
    · rw [Ne, monomial_eq_zero]
      exact one_ne_zero
    · rw [m.degree_monomial, ite_eq_right one_ne_zero]

 
theorem grob_in_homogeneous (I : Ideal (MvPolynomial σ k)) :
    (grobIn m I).IsHomogeneous (homogeneousSubmodule σ k) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨f, -, rfl⟩
  exact ⟨(m.degree f).degree, isHomogeneous_monomial 1 rfl⟩

 

@[book "prop:grob-macaulay"]
theorem grob_macaulay [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    (∃ b : Module.Basis (grobStd m I) k (MvPolynomial σ k ⧸ I),
        ∀ d, b d = Ideal.Quotient.mk I (monomial d.1 1)) ∧
      (I.IsHomogeneous (homogeneousSubmodule σ k) → ∀ d : ℕ,
        grobHilb I d = grobHilb (grobIn m I) d ∧
          grobHilb I d = {c | c ∈ grobStd m I ∧ c.degree = d}.ncard) := by
  constructor
  · let e := LinearEquiv.ofBijective (grobClass I (grobStd m I))
      ⟨grob_class_injective m I subset_rfl, grob_class_surjective m I⟩
    refine ⟨(basisRestrictSupport k (grobStd m I)).map e, fun d => ?_⟩
    rw [Module.Basis.map_apply, ← grob_basisRestrictSupport_apply]
    rfl
  · intro hI d
    refine ⟨?_, grob_hilb_eq m hI d⟩
    rw [grob_hilb_eq m hI d, grob_hilb_eq m (grob_in_homogeneous m I) d, grob_std_in]

end Standard

 

section Decide

variable {k : Type u} [Field k]

 
theorem grob_reduced_one {σ : Type v} (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ k)) :
    GrobReduced m J {1} ↔ (1 : MvPolynomial σ k) ∈ J := by
  constructor
  · exact fun h => h.basis.subset rfl
  · intro h
    refine ⟨grob_basis_of (Set.finite_singleton 1) (Set.singleton_subset_iff.mpr h) ?_ ?_, ?_, ?_⟩
    · rintro g rfl
      exact one_ne_zero
    · intro f _ _
      exact ⟨1, rfl, by rw [m.degree_one]; exact zero_le⟩
    · rintro g rfl
      exact m.leadingCoeff_one
    · rintro g rfl g' rfl hne
      exact absurd rfl hne

theorem grob_option_rename {σ : Type v} (f : MvPolynomial σ k) :
    optionEquivLeft k σ (rename some f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C, optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, optionEquivLeft_X_some, Polynomial.C_mul]

theorem grob_radical_aux {R S : Type*} [CommRing R] [CommRing S] (e : S ≃+* Polynomial R)
    (i : R →+* S) (t : S) (h1 : ∀ x, e (i x) = Polynomial.C x) (h2 : e t = Polynomial.X) {s : ℕ}
    (g : Fin s → R) (f : R) :
    (1 : S) ∈ Ideal.span (Set.range (fun j => i (g j)) ∪ {1 - t * i f}) ↔
      (1 : Polynomial R) ∈ (Ideal.span (Set.range g)).map Polynomial.C ⊔
        Ideal.span {1 - Polynomial.X * Polynomial.C f} := by
  set J := Ideal.span (Set.range (fun j => i (g j)) ∪ {1 - t * i f}) with hJ
  set K := (Ideal.span (Set.range g)).map Polynomial.C ⊔
    Ideal.span {1 - Polynomial.X * Polynomial.C f} with hK
  constructor
  · have h3 : J ≤ K.comap e := by
      rw [hJ, Ideal.span_le]
      rintro _ (⟨j, rfl⟩ | rfl)
      · change e (i (g j)) ∈ K
        rw [h1]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
      · change e (1 - t * i f) ∈ K
        rw [map_sub, map_one, map_mul, h1, h2]
        exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    intro h
    have h4 : e 1 ∈ K := h3 h
    rwa [map_one] at h4
  · have h3 : K ≤ J.comap e.symm := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨j, rfl⟩
        change e.symm (Polynomial.C (g j)) ∈ J
        rw [← h1, e.symm_apply_apply]
        exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
      · rintro _ rfl
        change e.symm (1 - Polynomial.X * Polynomial.C f) ∈ J
        rw [← h1, ← h2, ← map_mul, ← map_one e, ← map_sub, e.symm_apply_apply]
        exact Ideal.subset_span (Or.inr rfl)
    intro h
    have h4 : e.symm 1 ∈ J := h3 h
    rwa [map_one] at h4

 

@[book "prop:grob-radical-membership"]
theorem grob_radical_membership {n s : ℕ} (m : MonomialOrder (Option (Fin n)))
    (g : Fin s → MvPolynomial (Fin n) k) (f : MvPolynomial (Fin n) k) :
    f ∈ prspRadical (Ideal.span (Set.range g)) ↔
      GrobReduced m (Ideal.span (Set.range (fun i => rename some (g i)) ∪
        {1 - X none * rename some f})) {1} := by
  rw [nlst_rabinowitsch, grob_reduced_one]
  exact (grob_radical_aux (optionEquivLeft k (Fin n)).toRingEquiv (rename some).toRingHom (X none)
    grob_option_rename (optionEquivLeft_X_none k (Fin n)) g f).symm

 

@[book "prop:grob-intersection"]
theorem grob_intersection {σ : Type v} {s s' : ℕ} (f : Fin s → MvPolynomial σ k)
    (h : Fin s' → MvPolynomial σ k) :
    Ideal.span (Set.range f) ⊓ Ideal.span (Set.range h) =
      (Ideal.span (Set.range (fun i => X none * rename some (f i)) ∪
        Set.range fun j => (1 - X none) * rename some (h j))).comap
          (rename (R := k) (some : σ → Option σ)) := by
  set U : Ideal (MvPolynomial (Option σ) k) :=
    Ideal.span (Set.range (fun i => X none * rename some (f i)) ∪
      Set.range fun j => (1 - X none) * rename some (h j)) with hU
  have key : ∀ (a : MvPolynomial (Option σ) k) {s : ℕ} (p : Fin s → MvPolynomial σ k),
      (∀ i, a * rename some (p i) ∈ U) → ∀ x ∈ Ideal.span (Set.range p),
        a * rename some x ∈ U := by
    intro a s p hp x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hp i
    | zero => rw [map_zero, mul_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact U.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, mul_left_comm]
      exact U.mul_mem_left _ hx
  let ρ : MvPolynomial σ k → MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k :=
    fun c => aeval fun o => o.elim c X
  have hρ : ∀ c x, ρ c (rename some x) = x := by
    intro c x
    simp only [ρ]
    rw [aeval_rename]
    exact aeval_X_left_apply x
  have hρX : ∀ c, ρ c (X none) = c := fun c => by simp [ρ]
  apply le_antisymm
  · rintro x ⟨hx1, hx2⟩
    have h1 := key (X none) f (fun i => Ideal.subset_span (Or.inl ⟨i, rfl⟩)) x hx1
    have h2 := key (1 - X none) h (fun i => Ideal.subset_span (Or.inr ⟨i, rfl⟩)) x hx2
    have h3 := U.add_mem h1 h2
    rwa [← add_mul, add_sub_cancel, one_mul] at h3
  · intro x hx
    have h1 : U ≤ (Ideal.span (Set.range f)).comap (ρ 1) := by
      rw [hU, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change ρ 1 (X none * rename some (f i)) ∈ Ideal.span (Set.range f)
        rw [map_mul, hρX, hρ, one_mul]
        exact Ideal.subset_span ⟨i, rfl⟩
      · change ρ 1 ((1 - X none) * rename some (h j)) ∈ Ideal.span (Set.range f)
        rw [map_mul, map_sub, map_one, hρX, sub_self, zero_mul]
        exact Submodule.zero_mem _
    have h2 : U ≤ (Ideal.span (Set.range h)).comap (ρ 0) := by
      rw [hU, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change ρ 0 (X none * rename some (f i)) ∈ Ideal.span (Set.range h)
        rw [map_mul, hρX, zero_mul]
        exact Submodule.zero_mem _
      · change ρ 0 ((1 - X none) * rename some (h j)) ∈ Ideal.span (Set.range h)
        rw [map_mul, map_sub, map_one, hρX, hρ, sub_zero, one_mul]
        exact Ideal.subset_span ⟨j, rfl⟩
    have h3 := h1 hx
    have h4 := h2 hx
    rw [Ideal.mem_comap] at h3 h4
    change ρ 1 (rename some x) ∈ _ at h3
    change ρ 0 (rename some x) ∈ _ at h4
    rw [hρ] at h3 h4
    exact ⟨h3, h4⟩

end Decide

end Math3.A7
```
-/
