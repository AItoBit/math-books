import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D24

/-!
# Circuit and Proof Complexity

D24 · Research study edition · 2026

This working volume develops finite Boolean models and a sound tree-like resolution calculus. The target curriculum also includes circuit lower bounds, complexity classes and stronger proof systems. Those topics remain to be developed in this edition.

The code uses Lean 4.36.0 and its standard library. Each listing follows the explanation it checks. The printed and electronic versions are generated from this source. The formal results concern the definitions given here, with no claim of a general lower bound for Boolean circuits.

Study route: read Chapters 1–3 for computation models, then Chapters 4–6 for resolution. Chapter 7 gives a small refutation and exercises. Read each theorem's hypotheses before interpreting its conclusion.

-/

/-!
# 1. Formulas as trees

A Boolean formula records an expression as a tree. A repeated subexpression is counted each time it appears. For example, the expression formed by conjoining a variable with itself has three nodes, even though its value is the value of that variable.

The constructors below represent variables, negation, conjunction and disjunction. An assignment maps each natural-number variable to a Boolean. Evaluation follows the tree from its leaves to its root. The node count includes leaves, and depth counts edges on a longest root-to-leaf path.

Every formula has at least one node. Its depth is smaller than its node count. For a variable this reads zero less than one. A negation adds one to both quantities. At a binary node each child has fewer levels than nodes, and the maximum child depth is bounded by the sum of the child sizes minus one. Adding the root yields the claim.

Double negation and De Morgan's law follow by evaluating the possible Boolean values. These identities preserve the computed function. They can change the number of nodes, so semantic equivalence alone gives no equality of sizes.

Exercise 1. Explain why the depth bound is strict for a variable and for a chain of negations. Solution. A variable has depth zero and size one. Each negation increases both numbers by one, so the difference stays one.
-/

inductive Formula where
  | var (n : Nat)
  | neg (p : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  deriving Repr, DecidableEq

namespace Formula

def eval (v : Nat → Bool) : Formula → Bool
  | .var n => v n
  | .neg p => !(eval v p)
  | .conj p q => eval v p && eval v q
  | .disj p q => eval v p || eval v q

def nodes : Formula → Nat
  | .var _ => 1
  | .neg p => p.nodes + 1
  | .conj p q => p.nodes + q.nodes + 1
  | .disj p q => p.nodes + q.nodes + 1

def depth : Formula → Nat
  | .var _ => 0
  | .neg p => p.depth + 1
  | .conj p q => max p.depth q.depth + 1
  | .disj p q => max p.depth q.depth + 1

theorem nodes_pos (p : Formula) : 0 < p.nodes := by
  cases p <;> simp [nodes]

theorem depth_lt_nodes (p : Formula) : p.depth < p.nodes := by
  induction p with
  | var n => simp [depth, nodes]
  | neg p ih => simp only [depth, nodes]; omega
  | conj p q hp hq => simp only [depth, nodes]; omega
  | disj p q hp hq => simp only [depth, nodes]; omega

theorem double_neg (v : Nat → Bool) (p : Formula) :
    eval v (.neg (.neg p)) = eval v p := by
  simp [eval]

theorem deMorgan (v : Nat → Bool) (p q : Formula) :
    eval v (.neg (.conj p q)) = eval v (.disj (.neg p) (.neg q)) := by
  cases hp : eval v p <;> cases hq : eval v q <;> simp [eval, hp, hq]

theorem negation_depth_gap (p : Formula) :
    (Formula.neg p).nodes - (Formula.neg p).depth = p.nodes - p.depth := by
  simp [Formula.nodes, Formula.depth]

/-!
# 2. What an assignment can reveal

The variable list records occurrences from left to right. Repetitions are retained. The value of a formula depends only on the variables in this list, even when the assignment has infinitely many other entries.

To prove this locality property, induct on the formula. At a variable the agreement hypothesis applies directly. Negation uses the induction hypothesis unchanged. At a binary node, membership in either child list implies membership in the concatenated list. The two induction hypotheses then identify the child values, and applying the Boolean connective preserves equality.

The number of occurrences is at most the number of nodes. In the unary case the occurrence count stays fixed while the node count grows. In the binary case occurrence counts add, and the new root contributes one additional node.

Exercise 2. Can changing an unused variable change the output? Solution. No. If two assignments agree on each member of the variable list, the locality theorem gives equality of the outputs. The condition concerns variable names, so repeated occurrences cause no extra assumption.
-/

def vars : Formula → List Nat
  | .var n => [n]
  | .neg p => p.vars
  | .conj p q => p.vars ++ q.vars
  | .disj p q => p.vars ++ q.vars

theorem eval_agree (p : Formula) (v w : Nat → Bool)
    (h : ∀ n ∈ p.vars, v n = w n) : eval v p = eval w p := by
  induction p with
  | var n => exact h n (by simp [vars])
  | neg p ih => simp only [eval]; rw [ih (by simpa [vars] using h)]
  | conj p q hp hq =>
    have a : ∀ n ∈ p.vars, v n = w n := by
      intro n hn
      exact h n (by simp [vars, hn])
    have b : ∀ n ∈ q.vars, v n = w n := by
      intro n hn
      exact h n (by simp [vars, hn])
    simp only [eval, hp a, hq b]
  | disj p q hp hq =>
    have a : ∀ n ∈ p.vars, v n = w n := by
      intro n hn
      exact h n (by simp [vars, hn])
    have b : ∀ n ∈ q.vars, v n = w n := by
      intro n hn
      exact h n (by simp [vars, hn])
    simp only [eval, hp a, hq b]

theorem vars_le_nodes (p : Formula) : p.vars.length ≤ p.nodes := by
  induction p <;> simp_all [vars, nodes, List.length_append] <;> omega

end Formula

theorem unused_variables (p : Formula) (v w : Nat → Bool)
    (h : ∀ n ∈ p.vars, v n = w n) : Formula.eval v p = Formula.eval w p :=
  Formula.eval_agree p v w h

/-!
# 3. Circuits with reusable wires

A circuit can share an intermediate value. Here a straight-line program appends one Boolean result per instruction. An input reads the assignment, an inversion reads one earlier position, and a conjunction reads two positions. This simple interpreter returns false for an out-of-range wire. Well-formed circuits should additionally require every wire reference to point backward.

The state length grows by exactly one per instruction. Induction on the instruction list proves the length formula. Running two lists in sequence gives the same state as running their concatenation. The second fact lets a larger circuit reuse the state produced by a prefix.

Consider the four instructions in sampleCircuit. The first two store inputs at positions zero and one. The third stores their conjunction at position two. The last inverts it at position three. The resulting bit is NAND of the two inputs.

Exercise 3. What happens if an inversion refers to position 100 in an empty state? Solution. The lookup returns none, the default is false and inversion produces true. This behavior explains why a separate well-formedness condition matters when proving circuit complexity bounds.
-/

inductive Gate where
  | input (n : Nat)
  | inv (i : Nat)
  | both (i j : Nat)
  deriving Repr, DecidableEq

def Gate.read (v : Nat → Bool) (state : List Bool) : Gate → Bool
  | .input n => v n
  | .inv i => !(state[i]?.getD false)
  | .both i j => state[i]?.getD false && state[j]?.getD false

def execute (v : Nat → Bool) (state : List Bool) : List Gate → List Bool
  | [] => state
  | g :: gs => execute v (state ++ [g.read v state]) gs

theorem execute_length (v : Nat → Bool) (s : List Bool) (gs : List Gate) :
    (execute v s gs).length = s.length + gs.length := by
  induction gs generalizing s with
  | nil => simp [execute]
  | cons g gs ih => simp [execute, ih, List.length_append]; omega

theorem execute_append (v : Nat → Bool) (s : List Bool) (a b : List Gate) :
    execute v s (a ++ b) = execute v (execute v s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons g gs ih => simpa [execute] using ih (s ++ [g.read v s])

def sampleCircuit : List Gate := [.input 0, .input 1, .both 0 1, .inv 2]

theorem sample_output (v : Nat → Bool) :
    (execute v [] sampleCircuit)[3]? = some (!(v 0 && v 1)) := by
  simp [execute, sampleCircuit, Gate.read]

theorem missing_wire (v : Nat → Bool) :
    Gate.read v [] (.inv 100) = true := rfl

/-!
# 4. Clauses and assignments

A literal is a variable or its negation. A clause is a list of literals interpreted as their disjunction. A context is a list of clauses interpreted as their conjunction. The empty clause is false because it has no satisfying literal. The empty context is true for every assignment because there is no clause to check.

The append lemma states that satisfying the concatenation of two clauses is equivalent to satisfying at least one of them. In one direction the witness literal belongs to one of the two lists. In the other direction a witness in either list is also a witness in the concatenation. The cons lemma specializes the same reasoning to one leading literal.

Exercise 4. Is a clause containing both a variable and its negation always satisfied? Solution. Yes. If the variable is true, the positive literal is a witness. If it is false, the negative literal is a witness. This argument uses the two possible Boolean values.
-/

inductive Literal where
  | pos (n : Nat)
  | neg (n : Nat)
  deriving Repr, DecidableEq

def litVal (v : Nat → Bool) : Literal → Bool
  | .pos n => v n
  | .neg n => !(v n)

abbrev Clause := List Literal
abbrev Context := List Clause

def Satisfies (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, litVal v l = true

def Models (v : Nat → Bool) (g : Context) : Prop :=
  ∀ c ∈ g, Satisfies v c

theorem empty_unsatisfied (v : Nat → Bool) : ¬ Satisfies v [] := by
  simp [Satisfies]

theorem append_sat (v : Nat → Bool) (a b : Clause) :
    Satisfies v (a ++ b) ↔ Satisfies v a ∨ Satisfies v b := by
  simp [Satisfies, List.mem_append, or_and_right, exists_or]

theorem cons_sat (v : Nat → Bool) (l : Literal) (a : Clause) :
    Satisfies v (l :: a) ↔ litVal v l = true ∨ Satisfies v a := by
  simp [Satisfies]

theorem excluded_middle_clause (v : Nat → Bool) (n : Nat) :
    Satisfies v [.pos n, .neg n] := by
  cases h : v n <;> simp [Satisfies, litVal, h]

/-!
# 5. The resolution inference

Suppose one clause begins with a positive occurrence of a variable and another begins with its negative occurrence. Resolution removes these two designated occurrences and concatenates the remaining lists.

For soundness, fix an assignment satisfying both premises. If the pivot is false, the positive literal cannot witness satisfaction of the first premise. Its remaining literals must therefore contain a witness. If the pivot is true, the negative literal cannot witness satisfaction of the second premise, so its remaining literals contain a witness. The append lemma places that witness in the conclusion.

The rule allows repeated literals and tautological clauses. Its proof does not require the pivot to be absent from the remaining lists. A different representation might remove duplicates or allow arbitrary pivot positions, and would need corresponding rules.

Exercise 5. Resolve the unit clauses containing a variable and its negation. Solution. Both remaining lists are empty, so the resolvent is empty. Soundness rules out any assignment satisfying both unit clauses.
-/

theorem resolution_sound (v : Nat → Bool) (n : Nat) (a b : Clause)
    (ha : Satisfies v (.pos n :: a))
    (hb : Satisfies v (.neg n :: b)) : Satisfies v (a ++ b) := by
  rw [cons_sat] at ha hb
  rw [append_sat]
  cases hv : v n with
  | false =>
    left
    cases ha with
    | inl h => simp [litVal, hv] at h
    | inr h => exact h
  | true =>
    right
    cases hb with
    | inl h => simp [litVal, hv] at h
    | inr h => exact h

theorem complementary_units (v : Nat → Bool) (n : Nat)
    (a : Satisfies v [.pos n]) (b : Satisfies v [.neg n]) : False := by
  have h : Satisfies v ([] : Clause) := resolution_sound v n [] [] a b
  exact empty_unsatisfied v h

/-!
# 6. Trees of inferences

A derivation is built from an input clause or from two earlier derivations by resolution. The indexed type records the resulting clause. The soundness proof follows the construction of the derivation. An input is satisfied by the model hypothesis. A resolution node uses the soundness of both children and the one-step resolution lemma.

A refutation ends in the empty clause. If a model of the context existed, soundness would give a satisfying literal in the empty list. No such literal exists. Hence the context is unsatisfiable.

The lines function counts nodes in the derivation tree. The leaves function counts input occurrences. Every internal node has two children. Induction shows that the number of nodes plus one is twice the number of leaves. This is a statement about trees. A directed acyclic proof can reuse a previous derived clause and requires a different counting model.

Exercise 6. How many nodes are in a tree with four leaves? Solution. The identity gives lines plus one equal to eight, hence seven nodes. It does not assert that every context has a refutation with four leaves.
-/

inductive Derivation (g : Context) : Clause → Type where
  | input {c : Clause} : c ∈ g → Derivation g c
  | resolve {n : Nat} {a b : Clause} :
      Derivation g (.pos n :: a) → Derivation g (.neg n :: b) →
      Derivation g (a ++ b)

def lines {g : Context} {c : Clause} : Derivation g c → Nat
  | .input _ => 1
  | .resolve a b => lines a + lines b + 1

theorem derivation_sound {g : Context} {c : Clause}
    (d : Derivation g c) (v : Nat → Bool) (hv : Models v g) :
    Satisfies v c := by
  induction d with
  | input h => exact hv _ h
  | resolve a b ha hb => exact resolution_sound v _ _ _ ha hb

theorem refutation {g : Context} (d : Derivation g []) :
    ¬ ∃ v, Models v g := by
  intro h
  obtain ⟨v, hv⟩ := h
  exact empty_unsatisfied v (derivation_sound d v hv)

def leaves {g : Context} {c : Clause} : Derivation g c → Nat
  | .input _ => 1
  | .resolve a b => leaves a + leaves b

theorem tree_count {g : Context} {c : Clause} (d : Derivation g c) :
    lines d + 1 = 2 * leaves d := by
  induction d with
  | input h => rfl
  | resolve a b ha hb => simp only [lines, leaves]; omega

theorem lines_pos {g : Context} {c : Clause} (d : Derivation g c) :
    0 < lines d := by
  cases d <;> simp [lines]

theorem four_leaf_count {g : Context} {c : Clause}
    (d : Derivation g c) (h : leaves d = 4) : lines d = 7 := by
  have := tree_count d
  omega

/-!
# 7. A checked refutation

Take the context consisting of the two unit clauses for variable zero. The first input derives the positive clause and the second input derives the negative clause. Resolving them yields the empty clause. The constructed derivation has two leaves and one inference.

The refutation theorem converts this object into a statement that no assignment satisfies the context. This demonstrates the distinction between an object representing a proof and the proposition that a context is unsatisfiable.

Exercise 7. Check the circuit output for input bits true and false. Solution. The conjunction is false and its inversion is true. The the circuit output theorem theorem states the result for all assignments, so this instance follows by specialization.

The next development should formalize a well-formed circuit representation, prove simulation between models and develop a proof-search algorithm with explicit cost bounds. Broader lower-bound results require carefully stated proof systems and are outside the verified scope of this draft.

Further reading

Stephen A. Cook, The Complexity of Theorem-Proving Procedures, STOC 1971, pp. 151–158. https://www.cs.cmu.edu/~15455/resources/Cook1971-complx-thm-proof.pdf

Armin Haken, The Intractability of Resolution, Theoretical Computer Science 39, 1985, pp. 297–308. https://doi.org/10.1016/0304-3975(85)90144-6

Lean language reference, release notes for 4.36.0. https://lean-lang.org/doc/reference/latest/releases/v4.36.0/

Haken's lower bound concerns resolution proofs of a family of tautologies. It is not a lower bound for every proof system. Neither that theorem nor Cook's completeness theorem is formalized in this draft.
-/

def exampleContext : Context := [[.pos 0], [.neg 0]]

def exampleRefutation : Derivation exampleContext [] :=
  .resolve (a := []) (b := []) (n := 0)
    (.input (by decide)) (.input (by decide))

theorem example_unsat : ¬ ∃ v, Models v exampleContext :=
  refutation exampleRefutation

theorem example_lines : lines exampleRefutation = 3 := rfl

theorem circuit_true_false (v : Nat → Bool) (h₀ : v 0 = true)
    (h₁ : v 1 = false) : (execute v [] sampleCircuit)[3]? = some true := by
  rw [sample_output, h₀, h₁]
  rfl

/-!
# 8. Enumerating assignments

A brute-force truth table can enumerate all bit strings of a given length. Start with the one empty string. To extend each string, prepend either false or true. Every assignment on the first n variables then agrees with some enumerated string.

The number of strings doubles at each step. The proof of the length identity counts both branches. The coverage proof takes the first bit from the assignment and applies induction to the shifted assignment on the remaining variables.

Exercise 8. How many strings occur at length three? Solution. There are eight. The length theorem gives two to the third power. The enumeration is complete for assignments restricted to those three positions.

The coverage result gives existence of a matching string. It does not by itself prove a lower bound for all algorithms deciding satisfiability. A direct enumeration examines exponentially many candidates in the worst case, while other algorithms may use additional structure.
-/

def bitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitStrings n).map (false :: ·) ++ (bitStrings n).map (true :: ·)

theorem bitStrings_length (n : Nat) : (bitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [bitStrings, List.length_append, ih, Nat.pow_succ]
    omega

theorem bitStrings_cover (n : Nat) (v : Nat → Bool) :
    ∃ s ∈ bitStrings n, ∀ i < n, s[i]?.getD false = v i := by
  induction n generalizing v with
  | zero =>
    exact ⟨[], by simp [bitStrings], by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨s, hs, hv⟩ := ih (fun i => v (i + 1))
    have cover (b : Bool) (hb : b = v 0) :
        ∀ i < n + 1, (b :: s)[i]?.getD false = v i := by
      intro i hi
      cases i with
      | zero => simpa using hb
      | succ i =>
        simpa [Nat.succ_eq_add_one] using hv i (by omega)
    cases h : v 0 with
    | false =>
      refine ⟨false :: s, ?_, cover false h.symm⟩
      simp [bitStrings, hs]
    | true =>
      refine ⟨true :: s, ?_, cover true h.symm⟩
      simp [bitStrings, hs]

theorem eight_assignments : (bitStrings 3).length = 8 :=
  bitStrings_length 3

end D24

