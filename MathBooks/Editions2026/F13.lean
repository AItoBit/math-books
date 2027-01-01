import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Proof Systems and Their Interpretations

F13 · Proof Theory · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F13: Proof Theory*, version 0.1.85. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF13
/-!
## 1. Syntax and interpretation

A formula is an atom, bottom or an implication. A valuation interprets atoms as propositions and implication as a function between proofs. A proof tree records assumption leaves, implication introduction and implication elimination. Contexts are lists, so membership records which assumptions can be used.
-/
inductive Formula where
  | atom : Nat → Formula
  | bottom : Formula
  | impl : Formula → Formula → Formula
  deriving DecidableEq
def truth (v : Nat → Prop) : Formula → Prop
  | .atom n => v n
  | .bottom => False
  | .impl a b => truth v a → truth v b
inductive Proof : List Formula → Formula → Prop where
  | assumption {Γ p} : p ∈ Γ → Proof Γ p
  | intro {Γ p q} : Proof (p :: Γ) q → Proof Γ (.impl p q)
  | apply {Γ p q} : Proof Γ (.impl p q) → Proof Γ p → Proof Γ q
/-!
## 2. Soundness of derivations

Soundness is proved by induction on a proof tree. An assumption leaf is true by the context hypothesis. For introduction, extend the valuation hypothesis with the assumed antecedent. For elimination, apply the interpreted implication to the interpreted premise. The proof establishes the relation between these specific syntactic rules and their interpretation.
-/
theorem sound {Γ : List Formula} {p : Formula} (d : Proof Γ p)
    (v : Nat → Prop) (h : ∀ q ∈ Γ, truth v q) : truth v p := by
  induction d with
  | assumption hp => exact h _ hp
  | intro d ih =>
    intro hp
    apply ih
    intro q hq
    rcases List.mem_cons.mp hq with e | e
    · subst q; exact hp
    · exact h q e
  | apply d e ih₁ ih₂ => exact (ih₁ h) (ih₂ h)
/-!
## 3. Weakening

A proof can be transported to a context containing all its assumptions. Introduction extends both contexts with the same formula. The proof of membership splits between the new head and the old tail. The elimination case transports both subproofs. Lists may contain repeated assumptions, which does not affect the inclusion argument.
-/
theorem weaken {Γ Δ : List Formula} {p : Formula} (d : Proof Γ p)
    (h : ∀ q ∈ Γ, q ∈ Δ) : Proof Δ p := by
  induction d generalizing Δ with
  | assumption hp => exact .assumption (h _ hp)
  | intro d ih =>
    apply Proof.intro
    apply ih
    intro q hq
    rcases List.mem_cons.mp hq with e | e
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (h q e))
  | apply d e ih₁ ih₂ => exact .apply (ih₁ h) (ih₂ h)
/-!
## 4. Cut and composition

An identity proof assumes its antecedent and immediately returns it. Cut in this presentation is derived by introducing an implication and applying it to a proof of the antecedent. Composition uses weakening to move two implications into the extended context. This derived cut rule is not a cut-elimination theorem for a sequent calculus.
-/
theorem identity (Γ : List Formula) (p : Formula) : Proof Γ (.impl p p) :=
  .intro (.assumption (List.mem_cons_self ..))
theorem cut {Γ : List Formula} {p q : Formula} (a : Proof Γ p)
    (b : Proof (p :: Γ) q) : Proof Γ q :=
  .apply (.intro b) a
theorem modus_ponens {Γ : List Formula} {p q : Formula}
    (h : Proof Γ (.impl p q)) (hp : Proof Γ p) : Proof Γ q := .apply h hp
theorem compose {Γ : List Formula} {p q r : Formula}
    (h : Proof Γ (.impl p q)) (k : Proof Γ (.impl q r)) :
    Proof Γ (.impl p r) := by
  apply Proof.intro
  have emb : ∀ a ∈ Γ, a ∈ p :: Γ := fun _ ha => List.mem_cons.mpr (Or.inr ha)
  exact .apply (weaken k emb) (.apply (weaken h emb) (.assumption (List.mem_cons_self ..)))
theorem sound_closed {p : Formula} (h : Proof [] p) (v : Nat → Prop) :
    truth v p := sound h v (by simp)
/-!
## 5. Kripke semantics for implication

A world records the evidence currently available. We model worlds by natural numbers, with larger numbers representing extensions. An atomic valuation is persistent when any truth at one world remains true at each extension. To force an implication at a world, require that at every extension forcing its premise implies forcing its conclusion.

Forcing is persistent. Prove this by cases on the formula. The atom case uses the persistent valuation, bottom has no witnesses, and implication uses transitivity of the world order. This persistence is the point that makes implication introduction sound. When testing the implication at a later world, transport the original context to that world and add the premise. For implication elimination, use the implication at the current world, which is an extension of itself.
-/
def forces (V : Nat → Nat → Prop) (w : Nat) : Formula → Prop
  | .atom n => V w n
  | .bottom => False
  | .impl a b => ∀ v, w ≤ v → forces V v a → forces V v b

theorem forcing_persists {V : Nat → Nat → Prop}
    (mono : ∀ {w v n}, w ≤ v → V w n → V v n)
    {w v : Nat} (h : w ≤ v) (p : Formula) :
    forces V w p → forces V v p := by
  cases p with
  | atom n => exact mono h
  | bottom => exact id
  | impl a b =>
    intro hw x hvx hx
    exact hw x (Nat.le_trans h hvx) hx

theorem kripke_sound {Γ : List Formula} {p : Formula} (d : Proof Γ p)
    {V : Nat → Nat → Prop} (mono : ∀ {w v n}, w ≤ v → V w n → V v n)
    (w : Nat) (hw : ∀ a ∈ Γ, forces V w a) : forces V w p := by
  induction d generalizing w with
  | assumption hp => exact hw _ hp
  | intro d ih =>
    intro v hle ha
    apply ih
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact forcing_persists (V := V) (fun {w v n} => @mono w v n) hle b (hw b hb)
  | apply d e ih₁ ih₂ => exact ih₁ w hw w (Nat.le_refl w) (ih₂ w hw)

/-!
## 6. Separating classical validity and derivability

Peirce's law is the formula (((p implies q) implies p) implies p). A classical case split on p proves it. To refute derivability in our calculus, let atom zero be false at world zero and true from world one onward. Let atom one be false everywhere.

The implication p implies q fails at every world, since one can always move to a positive world where p holds and q fails. Thus (p implies q) implies p holds at world zero. Because p itself fails there, Peirce's law fails at world zero. Soundness rules out a closed derivation in this calculus.

**Exercise 6.1.** Suppose p is false in the classical interpretation and the antecedent of Peirce's law holds. Prove q follows whenever p is assumed by eliminating the contradiction, then apply the antecedent to that implication. The result is a proof of p under the original assumptions.
-/
def peirce : Formula :=
  .impl (.impl (.impl (.atom 0) (.atom 1)) (.atom 0)) (.atom 0)

def sampleValuation (w n : Nat) : Prop := 0 < w ∧ n = 0

theorem sample_mono {w v n : Nat} (h : w ≤ v) :
    sampleValuation w n → sampleValuation v n :=
  fun hw => ⟨Nat.lt_of_lt_of_le hw.1 h, hw.2⟩

theorem peirce_countermodel : ¬ forces sampleValuation 0 peirce := by
  intro valid
  apply Nat.lt_irrefl 0
  have antecedent :
      forces sampleValuation 0 (.impl (.impl (.atom 0) (.atom 1)) (.atom 0)) := by
    intro v _ h
    have impossible := h (v+1) (by omega) (show sampleValuation (v+1) 0 from
      ⟨Nat.zero_lt_succ v, rfl⟩)
    exact False.elim (Nat.one_ne_zero impossible.2)
  exact (valid 0 (Nat.le_refl 0) antecedent).1

theorem peirce_not_derivable : ¬ Proof [] peirce := by
  intro h
  exact peirce_countermodel (kripke_sound h (V := sampleValuation) (fun {w v n} => @sample_mono w v n) 0 (by simp))

theorem peirce_classically_valid (v : Nat → Prop) : truth v peirce := by
  classical
  intro h
  by_cases hp : v 0
  · exact hp
  · exact h (fun p => False.elim (hp p))

end EditionF13

/-!
## Scope and further study

The proof system is a small natural deduction calculus. Gentzen consistency, ordinal analysis, cut elimination and arithmetic incompleteness remain outside the checked scope.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
