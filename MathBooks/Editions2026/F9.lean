import MathBooks.Forcing
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
open MathBooks.Forcing
/-!
# Forcing with Finite Conditions

F9 · Forcing · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F9: Forcing*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF9
/-!
## 1. Meeting dense requirements

A condition is a finite Boolean sequence. A branch fits it when its first entries agree. A dense requirement can be met by extending any condition. A countable schedule of dense requirements can be met along one branch extending the initial condition. The repository's Forcing module supplies the construction and its proof.
-/
theorem simultaneous {D : Nat → Requirement} (h : ∀ n, Dense (D n))
    (p : Condition) : ∃ x, Fits x p ∧ ∀ n, Hits x (D n) := meet_countably h p
/-!
## 2. From branches to filters

The conditions fitted by a branch form a filter under the extension convention used here. A branch meeting all scheduled requirements gives a filter meeting them as well. A filter that stops at finite length need not determine a unique infinite branch, so unbounded length matters when recovering a branch.
-/
theorem filter_through {D : Nat → Requirement} (h : ∀ n, Dense (D n))
    (p : Condition) : ∃ G, GenericFor G D ∧ G p := generic_through h p
/-!
## 3. Avoiding a list

For a prescribed branch, any finite condition can be extended to disagree with it at a fresh position. Such avoidance is dense. Apply the countable meeting theorem to the list of branches to find a branch outside the list and extending the starting condition. The result is external to the given list.
-/
theorem escape_catalogue (ys : Nat → Branch) (p : Condition) :
    ∃ x, Fits x p ∧ ∀ n, x ≠ ys n := escape ys p
/-!
## 4. Compatibility and scope

Two conditions are compatible when a common extension exists. If one already extends the other, it is itself a witness. This finite-condition presentation illustrates the countable dense-set argument. It does not construct a ZFC generic extension or prove independence of the continuum hypothesis.
-/
theorem extension_compatible {p q : Condition} (e : Extends q p) : Compatible p q :=
  ⟨q, e, List.prefix_rfl⟩
end EditionF9

/-!
## Scope and further study

The existing repository module supplies the finite-condition construction. The forcing theorem for ZFC, preservation of cardinals and independence of CH are not formalized here.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [Forcing](https://github.com/AItoBit/math-books/blob/main/MathBooks/Forcing.lean)
-/
