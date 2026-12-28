import Init

set_option warningAsError true
set_option doc.verso.suggestions false

namespace Undergraduate.Logic

/-!
# Logic

## Truth under an assignment

A propositional formula is a finite expression built from variable
names, falsity, and connectives. Its syntax is independent of its
truth. The formula “if the lamp is on, then the room is lit” has
the same syntax whether or not the lamp is on. Its truth depends on
an assignment to its variables.

We evaluate formulas in Boolean logic. Falsity evaluates to false.
An implication is false precisely when its antecedent is true and
its consequent is false. This is a statement about truth values,
and the evaluation function implements it through Boolean negation
and disjunction.

### A worked valuation

Assign true to the lamp variable and false to the light variable.
Evaluation of the implication first negates the lamp value, giving
false. Its disjunction with the light value is still false. Thus
this assignment is a counterexample to validity of the implication.
In contrast, the implication from any variable to itself is valid:
if the value is false, its negation is true, and if it is true,
the consequent already supplies truth.
-/

inductive Formula where
  | var : Nat → Formula
  | bot : Formula
  | conj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula

def Formula.eval (s : Nat → Bool) : Formula → Bool
  | .var n => s n
  | .bot => false
  | .conj p q => p.eval s && q.eval s
  | .imp p q => !p.eval s || q.eval s

def Valid (p : Formula) : Prop := ∀ s, p.eval s = true

theorem self_imp_valid (p : Formula) : Valid (.imp p p) := by
  intro s
  change (!p.eval s || p.eval s) = true
  cases p.eval s <;> rfl

theorem distinct_variables_counterexample : ¬ Valid (.imp (.var 0) (.var 1)) := by
  intro valid
  have h := valid (fun n => n == 0)
  change false = true at h
  cases h

/-!
## Substitution

A substitution replaces each variable by a formula. It acts on
compound formulas by performing the replacement in each constituent.
To evaluate a substituted formula, one can instead evaluate each
replacement first and feed the resulting assignment into the original
formula.

**Proof.** Induct on the original formula. At a variable both methods
give the value of its replacement. Falsity is independent of the
assignment. For a conjunction, the induction hypotheses identify
the two values on each side of the connective. Implication uses the
same two equalities before applying Boolean negation and disjunction.
-/

def Formula.subst (σ : Nat → Formula) : Formula → Formula
  | .var n => σ n
  | .bot => .bot
  | .conj p q => .conj (p.subst σ) (q.subst σ)
  | .imp p q => .imp (p.subst σ) (q.subst σ)

theorem eval_subst (p : Formula) (σ : Nat → Formula) (s : Nat → Bool) :
    (p.subst σ).eval s = p.eval (fun n => (σ n).eval s) := by
  induction p with
  | var n => rfl
  | bot => rfl
  | conj p q hp hq => simp only [Formula.subst, Formula.eval, hp, hq]
  | imp p q hp hq => simp only [Formula.subst, Formula.eval, hp, hq]

/-!
**Exercise.** Prove that a substitution instance of a valid formula is
valid. Which direction can fail?

**Solution.** Fix a valuation of the replacement formulas and use
the evaluation theorem. Validity of the original formula applies to
the resulting assignment. The reverse can fail when the substitution
identifies distinct variables. For example, replacing both variables
of the earlier invalid implication by variable zero gives a valid
implication from that variable to itself.
-/

theorem valid_subst {p : Formula} (h : Valid p) (σ : Nat → Formula) :
    Valid (p.subst σ) := by
  intro s
  rw [eval_subst]
  exact h _

theorem identified_variables_valid :
    Valid ((Formula.imp (.var 0) (.var 1)).subst (fun _ => .var 0)) :=
  self_imp_valid (.var 0)

end Undergraduate.Logic

#print axioms Undergraduate.Logic.eval_subst
#print axioms Undergraduate.Logic.valid_subst
