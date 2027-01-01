import MathBooks.ModelTheory
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
open MathBooks.ModelTheory
/-!
# Models Through Finite Observations

F8 · Model Theory · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F8: Model Theory*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF8
universe u v w
/-!
## 1. Elementary maps

An elementary embedding preserves and reflects every first-order formula under the transported assignment. Composing two such maps transports truth through the intermediate structure. The underlying graph syntax and embedding definitions are supplied by the existing Model Theory module in this repository.
-/
theorem elementary_chain {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    (f : Embedding G H) (g : Embedding H K)
    (hf : f.IsElementary) (hg : g.IsElementary) : (g.comp f).IsElementary :=
  Embedding.isElementary_comp hf hg
/-!
## 2. Recovering an elementary map

Suppose the second map and the composite are elementary. For any formula, compare truth in the source with truth in the final structure, then compare the intermediate structure with that same final structure. Transitivity of equivalence gives elementarity of the first map.
-/
theorem elementary_cancel {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    (f : Embedding G H) (g : Embedding H K)
    (hg : g.IsElementary) (hgf : (g.comp f).IsElementary) : f.IsElementary :=
  Embedding.isElementary_of_comp hg hgf
/-!
## 3. A bounded observation game

Back-and-forth relations track how many further choices can be matched while preserving atomic facts. A formula whose quantifier rank is at most that budget cannot distinguish the two assignments. The theorem invokes the existing formal induction for graph formulas. It does not assert that a fixed finite game settles every first-order question.
-/
theorem bounded_observation {G : Digraph.{u}} {H : Digraph.{v}}
    (p : FirstOrder) {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : BackAndForth G H n s t) (hn : p.rank ≤ n) :
    p.eval G s ↔ p.eval H t := FirstOrder.eval_iff_of_backAndForth p h hn
/-!
## 4. Consequence and assumptions

A semantic consequence means that every model of the assumptions satisfies the conclusion. Moving one extra assumption into the antecedent of a conditional preserves consequence. This is a semantic deduction theorem. Compactness, saturation and categoricity need separate constructions beyond the results collected here.
-/
theorem consequence_with_assumption (T : GraphSentence → Prop) (p q : GraphSentence) :
    GraphEntails.{u} (fun r => T r ∨ r = p) q ↔ GraphEntails.{u} T (graphConditional p q) :=
  graphEntails_deduction T p q
/-!
## 5. Composing finite observation games

A back-and-forth game with a fixed budget compares assignments by matching new choices in either structure. These comparisons compose. Given a match from G to H and another from H to K, send a choice in G to H and then to K. For a choice in K, travel in the reverse direction. Both moves use one round of the original games. The induction hypothesis composes the two resulting matches at the smaller budget.

At zero rounds only atomic observations matter. For equality and adjacency, compose the equivalence in the first match with the equivalence in the second match. The successor case also carries this atomic agreement along.

**Exercise 5.1.** Reverse a match. At zero rounds, reverse the atomic equivalences. At positive budget, answer each move with the opposite extension rule of the given match and reverse the resulting smaller match.
-/
theorem match_comp {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier} {r : Nat → K.Carrier}
    (h : BackAndForth G H n s t) (k : BackAndForth H K n t r) :
    BackAndForth G K n s r := by
  induction n generalizing s t r with
  | zero =>
    exact ⟨fun i j => (h.1 i j).trans (k.1 i j),
      fun i j => (h.2 i j).trans (k.2 i j)⟩
  | succ n ih =>
    refine ⟨⟨fun i j => (h.1.1 i j).trans (k.1.1 i j),
      fun i j => (h.1.2 i j).trans (k.1.2 i j)⟩, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := h.2.1 x
      obtain ⟨z, hz⟩ := k.2.1 y
      exact ⟨z, ih hy hz⟩
    · intro z
      obtain ⟨y, hy⟩ := k.2.2 z
      obtain ⟨x, hx⟩ := h.2.2 y
      exact ⟨x, ih hx hy⟩

theorem match_symm {G : Digraph.{u}} {H : Digraph.{v}}
    {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : BackAndForth G H n s t) : BackAndForth H G n t s := by
  induction n generalizing s t with
  | zero => exact ⟨fun i j => (h.1 i j).symm, fun i j => (h.2 i j).symm⟩
  | succ n ih =>
    refine ⟨⟨fun i j => (h.1.1 i j).symm, fun i j => (h.1.2 i j).symm⟩, ?_, ?_⟩
    · intro y
      obtain ⟨x, hx⟩ := h.2.2 y
      exact ⟨x, ih hx⟩
    · intro x
      obtain ⟨y, hy⟩ := h.2.1 x
      exact ⟨y, ih hy⟩

theorem match_refl (G : Digraph.{u}) (n : Nat) (s : Nat → G.Carrier) :
    BackAndForth G G n s s := by
  induction n generalizing s with
  | zero => exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | succ n ih =>
    exact ⟨⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
      fun x => ⟨x, ih (extend s x)⟩, fun x => ⟨x, ih (extend s x)⟩⟩

/-!
## 6. Passing from finite ranks to agreement on all formulas

Every finite first-order formula has a quantifier rank. Suppose two fixed assignments admit a back-and-forth match at every natural-number budget. For a given formula, choose its rank as the budget and apply the bounded observation theorem. The bound required by that theorem is then reflexive. This implication does not require the matches for different budgets to come from a single strategy.
-/
theorem all_ranks_agree {G : Digraph.{u}} {H : Digraph.{v}}
    {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : ∀ n, BackAndForth G H n s t) (p : FirstOrder) :
    p.eval G s ↔ p.eval H t :=
  bounded_observation p (h p.rank) (Nat.le_refl _)

end EditionF8

/-!
## Scope and further study

The existing repository module supplies graph formulas and back-and-forth results. General compactness, saturation, categoricity and stability are not established in this edition.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [ModelTheory](https://github.com/AItoBit/math-books/blob/main/MathBooks/ModelTheory.lean)
* [ModelTheoryCourse](https://github.com/AItoBit/math-books/blob/main/MathBooks/ModelTheoryCourse.lean)
-/
