import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace C37

/-!
# Reinforcement Learning

## The journey nobody took

The dispatch team has a spreadsheet with a million trips. Each row shows the vehicle locations, an action, its logged probability, the travel time and the next dispatch state. A proposed rule would sometimes send the last available vehicle across a river. The old rule never did so. A flexible predictor assigns a return to the missing decision. A manager would like to know whether the new rule is better.

Before opening the spreadsheet, draw two histories. In the first, the vehicle crosses, completes the job and returns before the next call. In the second it crosses, a second call arrives and the dispatcher has to serve it from far away. A model of the immediate trip is inadequate if these continuations matter. The decision being priced includes a change in the distribution of future decisions.

This book asks how to defend a choice of policy mathematically. Sometimes the answer is a number accompanied by a policy attaining it. Sometimes it is an interval and a pair of possible environments at opposite ends. Occasionally the useful output is a decision about which missing measurement to purchase. In each case we want to know which inputs the conclusion actually uses.

## Three readings of a table

In planning, a table of state values is a claim about the future. To test it, use the transition rule to ask what can be obtained by acting now and following the table afterward. With finitely many decisions left, the terminal row supplies a place to begin. At an indefinite horizon a discount and a comparison principle can instead turn a family of local inequalities into a global certificate.

In learning, a table is a mutable object. Someone chooses which entry to change, which successor to consult and what fraction of the new target to retain. A statement about the mean transition does not automatically hold for every observed transition. We shall work out what a logged update can guarantee and which additional information is needed to control a sequence of updates.

In evaluation, a table may describe observations made under a different policy. An excellent fit to the recorded entries leaves a question about the rest. The uncertainty in a difference of two readings depends on how they share those entries. Keeping track of the common experiment becomes essential when the policy under review changes the routes taken.

## How the four parts fit together

Chapters 1–15 build an optimal controller for a finite clock with finite action menus and explicitly branching lotteries. Work out the low-speed machine example by hand before reading its recursion. Then follow the same proof technique through approximate scores and transition error. In the last example the policy has no real choice of action. That detail determines what the sharp bound means.

Chapters 16–30 study discounted control. The primitive objects are linear, positive, constant-preserving readings of tables. A supplied evaluation solves the policy equation exactly. A supplied occupancy solves a different equation, measuring use of states. Check when each witness is needed. The home-and-trap example constructs the witnesses and exposes the error from averaging an advantage under the wrong policy.

Chapters 31–45 turn to observations. A trajectory file can be read forward as a sequence of targets or backward through traces of past features. The conditions under which these calculations agree are worth as much as the identity. A second line of argument studies asynchronous updates and the role of repeated coverage. Keep a separate column for noise, even in a simulation whose average transition model is known perfectly.

Chapters 46–65 treat the log as a source of information about a policy change. Parts of the calculation use an exact population table with known masses. Later the input is a range of possible returns. The final decision is a game with an explicit information order. The operator can measure one unknown coordinate, then randomize once for an episode. The adversary selects a world without seeing the outcome of that randomization.

## A route through the proofs

This volume assumes C24, Control Theory, and C12, Mathematics of Machine Learning. Familiarity with conditional expectation and optimization helps with interpretation. The formal calculations use rational arithmetic and explicitly specified readings. State spaces need not all be finite. Where an extremum, a covering list, an evaluator or a bound is required, it appears in the hypotheses or is constructed in the chapter.

The local notation restarts at the four parts. A discount called d in the second part is called g in the third. The fourth uses d for a signed difference or the magnitude of a downside. Read each new definition with its units. An occupancy is generally unnormalized. A trajectory probability has total mass one in an ordinary population experiment. A contrast can have negative entries.

Each mathematical chapter contains two solved exercises. Before opening a solution, try to remove one assumption or reverse a comparison. Find the exact step in the argument that would fail. Lean declarations accompany the arguments, with definitions placed near first use. A reader checking a theorem should look at the type before the tactics, especially the order of universal and existential variables.

The research seminar in Chapter 66 includes a reproducible experiment and pointers into current work. The proofs cover the precise mathematical models developed here. They make no statistical promise for a new log without the stated assumptions, and they do not certify the behavior of a floating-point implementation or a learned simulator.
-/

/-!
# 1. A lottery behind a transition

A machine is running slowly. Taking it out of service costs the output of a shift. A repair might restore full speed, or it might leave the machine exactly as it was. Is the repair worth attempting? The answer will depend on how many shifts remain, how a failed attempt is charged and what the owner receives for the machine when production stops. Keep those questions in view while we decide what one step of an experiment means.

**Figure 1 · One interaction.** The current state and the action determine a lottery over the immediate reward and the successor.

There are two kinds of uncertainty here. The machine may react unpredictably even when its mechanism is known. The engineer may also have too little data to specify that mechanism. Our first task is planning with a given mechanism. Later we will compare plans made with two different mechanisms. An accurate solution of a planning problem can be a poor guide to the plant on the floor.

## A finite experiment with exact weights

A lottery on X is a leaf carrying a value in X or a fork carrying two lotteries and a rational p between zero and one inclusive. Go left with probability p and right with probability 1−p. Each fork comes with proofs of its two weight constraints. An observation f assigns a rational number to each possible output. Its mean is f at a leaf and the weighted combination of the two means at a fork. A separate test All(P) asks whether P holds at every leaf, including those along branches of weight zero.

One use of this representation will take X to be pairs of a payment and a state. This allows an expensive failure to tend to leave the machine in a poor condition. There is no assumption of independence between the coordinates. For the moment, even the type of the output is left open.
-/

section

variable {X Y S A H : Type}

inductive bpLaw (X : Type) where
  | leaf (x : X)
  | fork (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
      (l r : bpLaw X)

def bpMean (f : X → Rat) : bpLaw X → Rat
  | .leaf x => f x
  | .fork p _ _ l r =>
    p * bpMean f l + (1-p) * bpMean f r

def bpAll (P : X → Prop) : bpLaw X → Prop
  | .leaf x => P x
  | .fork _ _ _ l r => bpAll P l ∧ bpAll P r

/-!
**Lemma 1.1 · The price of a sure payment.** A constant observation c has mean c under every lottery.

**Proof.** At a leaf this is evaluation of a constant. At a fork both child means are c by induction. Their weighted sum is pc+(1−p)c, which is c. The statement includes a fork with either weight zero.
-/

theorem bpConst (c : Rat) (d : bpLaw X) :
    bpMean (fun _ => c) d = c := by
  induction d with
  | leaf => rfl
  | fork p lo hi l r u v =>
    rw [bpMean, u, v]
    grind

/-!
**Exercise 1.2 · The order of the draws.** Offer 9 with probability one third. On the remaining branch toss a fair coin for 3 or −6. Calculate the mean payment, using the identity function to read the payment at each leaf.

**Solution.** The conditional mean on the second branch is −3/2. Weighting it by two thirds gives −1. The first branch contributes 3, leaving a mean of 2. Giving the three terminal payments equal weights happens to give the same answer here because the two branch probabilities on the second draw are both one half.
-/

theorem bpNested :
    bpMean (fun x : Rat => x)
      (.fork (1/3) (by grind) (by grind) (.leaf 9)
        (.fork (1/2) (by grind) (by grind)
          (.leaf 3) (.leaf (-6)))) = 2 := by
  simp only [bpMean]
  grind

/-!
## A test on the full tree

Suppose the engineer gives a lower estimate f and an upper estimate g of the same bill, with the comparison recorded for each possible output. We want an inequality on the two budgets before any draw. Checking every output appearing in a tree can be much cheaper than comparing two functions on an entire state space. In particular, no enumeration of that space is built into our experiment.

**Proposition 1.3 · Order of means.** If f(x) ≤ g(x) at all leaves of a lottery, the mean of f is at most the mean of g.

**Proof.** Descend to the children. The hypothesis splits into a comparison on each child. Inductively both pairs of child means are ordered. The left weight p and right weight 1−p are nonnegative. Multiply the respective inequalities by those weights and add. A single leaf uses its comparison directly.
-/

theorem bpMeanLe (d : bpLaw X) (f g : X → Rat)
    (h : bpAll (fun x => f x ≤ g x) d) :
    bpMean f d ≤ bpMean g d := by
  induction d with
  | leaf => exact h
  | fork p lo hi l r u v =>
    rw [bpAll] at h
    have a := Rat.mul_le_mul_of_nonneg_left (u h.1) lo
    have b := Rat.mul_le_mul_of_nonneg_left (v h.2)
      (show 0 ≤ 1-p by grind)
    rw [bpMean, bpMean]
    grind

/-!
**Exercise 1.4 · An invisible branch.** Find a rational lottery with mean zero for the identity observation in which the test that every leaf equals zero fails.

**Solution.** Place 5 on the left and 0 on the right and take the left weight to be zero. The weighted sum is zero. The full test still checks the left leaf and fails there. We will sometimes impose a condition at every leaf for ease of verification, even when a weaker condition about positive probabilities would suffice.
-/

theorem bpInvisible :
    ∃ d : bpLaw Rat, bpMean (fun x => x) d = 0 ∧
      ¬ bpAll (fun x => x = 0) d := by
  refine ⟨.fork 0 (by grind) (by grind)
    (.leaf 5) (.leaf 0), by simp only [bpMean]; grind, ?_⟩
  simp [bpAll]

/-!
# 2. What averaging preserves

A reward table records the sale value of today's output. A second table records the value of the machine handed to tomorrow's operator. Should we average the tables separately or add their entries on each simulated transition and average the resulting total? The question matters when tomorrow's value comes from a different program. The accountant may have access only to summaries of two calculations.

In this chapter the two observations always refer to the same draw. This convention also applies to a difference of observations. To compare outputs from two plants we would first have to explain how the plants are sampled. Returning the same number of simulation records from each plant does not by itself say what pairs of outputs should be compared.

## Linear accounting

Write E for the mean under a particular lottery. We establish the rule for E(af+bg) with arbitrary rational coefficients. Negative multipliers are useful when the two observations are two estimates of the same quantity. The proof uses distribution of multiplication over addition. No sign argument is involved in that identity.

**Theorem 2.1 · Two accounts.** For any f and g on a common output type, rational a and b and lottery d, the mean of af+bg is a times the mean of f plus b times the mean of g.

**Proof.** A leaf gives equality by evaluation. At a fork apply the claim to each of the child means on the left side. Distribute the two branch weights. Regrouping the terms involving a gives a times the weighted mean of f, and regrouping those involving b gives b times the weighted mean of g.
-/

theorem bpLinear (d : bpLaw X) (a b : Rat)
    (f g : X → Rat) :
    bpMean (fun x => a*f x + b*g x) d =
      a*bpMean f d + b*bpMean g d := by
  induction d with
  | leaf => rfl
  | fork p lo hi l r u v =>
    rw [bpMean, u, v, bpMean, bpMean]
    grind

/-!
**Exercise 2.2 · A difference on one draw.** Express the mean of f−g as a difference of two means. Explain where the use of a common draw occurs in this identity.

**Solution.** Take coefficients 1 and −1 in Theorem 2.1. The function on the left subtracts two observations at the very same output x. Simplifying the weights gives the difference of the individual means under d. The formal proof carries out the same distribution directly on the tree.
-/

theorem bpMinus (d : bpLaw X) (f g : X → Rat) :
    bpMean (fun x => f x - g x) d =
      bpMean f d - bpMean g d := by
  induction d with
  | leaf => rfl
  | fork p lo hi l r u v =>
    rw [bpMean, u, v, bpMean, bpMean]
    grind

/-!
## From local comparisons to a budget

An analysis often supplies an error allowance c only for the states visited by a particular draw. For example, a predictor may extrapolate poorly beyond the legal charge levels of a battery. The next two rules give convenient choices. One checks a family of leaf inequalities. The other uses a global comparison and avoids a fresh traversal of the tree in the mathematics of every application.

**Lemma 2.3 · A uniform allowance.** If f(x) ≤ g(x)+c at each leaf of d then E(f) ≤ E(g)+c. The allowance c can have either sign.

**Proof.** Compare f and the observation x mapped to g(x)+c using the leaf test. The latter observation has mean E(g)+c by linearity and the constant rule. Equivalently, in the direct induction the two child allowances contribute pc and (1−p)c, a total of c.
-/

theorem bpAllowance (d : bpLaw X) (f g : X → Rat)
    (c : Rat) (h : bpAll (fun x => f x ≤ g x+c) d) :
    bpMean f d ≤ bpMean g d+c := by
  induction d with
  | leaf => exact h
  | fork p lo hi l r u v =>
    rw [bpAll] at h
    have a := Rat.mul_le_mul_of_nonneg_left (u h.1) lo
    have b := Rat.mul_le_mul_of_nonneg_left (v h.2)
      (show 0 ≤ 1-p by grind)
    rw [bpMean, bpMean]
    grind

/-!
**Exercise 2.4 · An estimate valid everywhere.** Suppose f(x) ≤ g(x)+c for every x. Show that the mean comparison with allowance c holds for any d on this type.

**Solution.** It suffices to verify the full leaf test. On a leaf use the uniform hypothesis at its output. On a fork combine the tests for the two child trees. Apply the preceding lemma. In particular c = 0 transfers a global order to the means.
-/

theorem bpUniform (d : bpLaw X) (f g : X → Rat)
    (c : Rat) (h : ∀ x, f x ≤ g x+c) :
    bpMean f d ≤ bpMean g d+c := by
  apply bpAllowance
  induction d with
  | leaf x => exact h x
  | fork p lo hi l r u v => exact ⟨u,v⟩

/-!
# 3. Choosing from a finite menu

A repair shop may offer inspection, a complete overhaul or an exchange for another machine. A planner will eventually attach a number to each available action. It needs to send an instruction to the shop as well as report the winning number. If two instructions earn the same value, a rule for choosing between them helps an auditor reproduce the plan.

## A tournament with a recorded winner

Use a nonempty finite binary tree to list actions. A tip holds a single action. A match compares the winners of two smaller menus. An action is available if it occurs at a tip, and a repeated action is allowed. The score f(a) of action a is rational. The procedure Pick compares the two scores at a match and takes the left winner in case of equality. We use the name Top for the score of the chosen action.

This encoding allows a different tree in every state. A terminal value will be used at the end of an episode. At an earlier stage even a state in which there is nothing interesting to do must have some action, such as an idle step. That convention prevents an undefined best score on an empty list.
-/

inductive bpMenu (A : Type) where
  | tip (a : A)
  | pair (l r : bpMenu A)

def bpHas (a : A) : bpMenu A → Prop
  | .tip b => a = b
  | .pair l r => bpHas a l ∨ bpHas a r

def bpPick (f : A → Rat) : bpMenu A → A
  | .tip a => a
  | .pair l r =>
    let a := bpPick f l
    let b := bpPick f r
    if f b ≤ f a then a else b

def bpTop (m : bpMenu A) (f : A → Rat) : Rat :=
  f (bpPick f m)

/-!
**Lemma 3.1 · The winner is available.** The action returned by Pick occurs in the menu.

**Proof.** At a tip the selected action equals the listed one. At a match the two recursive calls have selected members of their respective submenus. The comparison returns one of those two members. Record the side that supplied it.
-/

theorem bpMember (m : bpMenu A) (f : A → Rat) :
    bpHas (bpPick f m) m := by
  induction m with
  | tip => rfl
  | pair l r u v =>
    rw [bpHas, bpPick]
    split
    · exact Or.inl u
    · exact Or.inr v

/-!
**Exercise 3.2 · A tie in the last match.** Let a and b have equal scores under f. Show that the two-tip menu with a on the left and b on the right selects a.

**Solution.** The recursive calls return a and b respectively. The test asks whether the score of b is at most the score of a. Equality makes this test true, so the procedure takes a.
-/

theorem bpTie (a b : A) (f : A → Rat)
    (h : f a = f b) :
    bpPick f (.pair (.tip a) (.tip b)) = a := by
  simp only [bpPick]
  exact ite_eq_left (by grind : f b ≤ f a)

/-!
## The comparison used by planning

A score table can have values on actions that the shop would refuse. Such entries should play no role in the optimum. Notice the membership hypothesis in the next result. It lets the same type of instructions serve multiple states and still keeps the optimization local.

**Theorem 3.3 · Maximum over the menu.** Every available a has score f(a) at most Top for the given menu and f.

**Proof.** At a tip use the equality supplied by membership. At a match each child winner scores at least as much as every action in that child, by induction. The comparison selects the larger of these scores. Follow the membership of a to one child and use transitivity through that child's winning score.
-/

theorem bpMax (m : bpMenu A) (f : A → Rat)
    (a : A) (h : bpHas a m) : f a ≤ bpTop m f := by
  unfold bpTop
  induction m with
  | tip b =>
    change a = b at h
    rw [h, bpPick]
    exact Rat.le_refl
  | pair l r u v =>
    rw [bpHas] at h
    rw [bpPick]
    rcases h with h | h
    · have := u h
      split <;> grind
    · have := v h
      split <;> grind

/-!
**Exercise 3.4 · An audit without running the tournament.** For any proposed ceiling z prove that Top is at most z exactly when every available action has score at most z.

**Solution.** Given a ceiling on Top apply Theorem 3.3 to each available action. For the converse, test the proposed family of inequalities on the selected action, which is available by Lemma 3.1. The procedure's treatment of ties makes no appearance in this last argument.
-/

theorem bpCeiling (m : bpMenu A) (f : A → Rat)
    (z : Rat) :
    bpTop m f ≤ z ↔ ∀ a, bpHas a m → f a ≤ z := by
  constructor
  · intro h a ha
    exact Rat.le_trans (bpMax m f a ha) h
  · intro h
    exact h _ (bpMember m f)

/-!
# 4. The action value of waiting

A bid arrives for stock that can be sold today or held for one more quote. Selling today pays immediately and leaves the store empty. Waiting pays a storage fee and leaves a chance of a better sale. Treating the best immediate payment as the value of an action would hide the reason to wait. The missing ingredient is a continuation value, a proposed assessment of what one can earn starting from tomorrow's state.

**Figure 4 · A risky continuation.** Waiting costs one unit now. The two equally likely terminal stock values are twelve and zero.

## The interface of a decision problem

A world M has state type S and action type A. It assigns a nonempty finite menu to each state. For every state s and action a it supplies a lottery D(s,a) on pairs (r,t), where r is a rational reward and t is the next state. The draw function has values even for unavailable actions. The model uses these entries only in calculations that explicitly allow such an action. No optimization or legal policy has to call them.

For a continuation v from S to the rationals, define the action value Q(v,s,a) as the mean of r+v(t) under D(s,a). We use undiscounted returns and a finite clock. A Bellman backup B(v) at state s is the top score in the current menu for the scores Q(v,s,a). This definition makes sense even when v is an inaccurate forecast.
-/

structure bpWorld (S A : Type) where
  menu : S → bpMenu A
  draw : S → A → bpLaw (Rat × S)

def bpQ (M : bpWorld S A) (v : S → Rat)
    (s : S) (a : A) : Rat :=
  bpMean (fun z => z.1 + v z.2) (M.draw s a)

def bpB (M : bpWorld S A) (v : S → Rat)
    (s : S) : Rat :=
  bpTop (M.menu s) (bpQ M v s)

/-!
**Proposition 4.1 · The value of a sure transition.** If the model draws the pair (r,t) with a single leaf at (s,a), then Q(v,s,a) = r+v(t) for any v.

**Proof.** Substitute the given tree for the draw in the action value. The mean at a leaf evaluates its observation on the pair.
-/

theorem bpSure (M : bpWorld S A) (v : S → Rat)
    (s t : S) (a : A) (r : Rat)
    (h : M.draw s a = .leaf (r,t)) :
    bpQ M v s a = r + v t := by
  unfold bpQ
  rw [h, bpMean]

/-!
For a single decision, label the current stock by true and an empty store by false. The action true sells for 4 and leaves the store empty. The action false pays 1 for storage. With equal probabilities the stock survives or spoils. Use terminal value 12 for surviving stock and 0 for an empty store. At an empty store we supply just a zero-payment idle action.
-/

def bpStock : bpWorld Bool Bool where
  menu s := if s then .pair (.tip true) (.tip false)
    else .tip false
  draw s a :=
    if s then
      if a then .leaf (4,false)
      else .fork (1/2) (by grind) (by grind)
        (.leaf (-1,true)) (.leaf (-1,false))
    else .leaf (0,false)

/-!
**Exercise 4.2 · Pay to wait.** In the stock problem at true, compute the score of selling, the score of waiting and the backed up value.

**Solution.** Selling brings 4 and no continuation. The two possible returns on waiting are 11 and −1. Their mean is 5. Waiting wins by one unit despite an immediate cost.
-/

theorem bpWait :
    let v : Bool → Rat := fun s => if s then 12 else 0
    bpQ bpStock v true true = 4 ∧
    bpQ bpStock v true false = 5 ∧
    bpB bpStock v true = 5 := by
  simp only [bpB, bpTop, bpPick, bpQ, bpStock, bpMean,
    Bool.false_eq_true, ↓reduceIte]
  grind [bpMean]

/-!
## A comparison independent of the reward scale

The owner might ask whether a revised forecast, increasing each continuation by at most c, could increase an action score by more than c. The two calculations use the same transition mechanism. An extremely large reward on a rare branch will occur in both calculations. This common term disappears from the comparison before averaging.

**Lemma 4.3 · Propagate one allowance.** Suppose u(t) ≤ v(t)+c at every state t. Then Q(u,s,a) ≤ Q(v,s,a)+c for every s and a.

**Proof.** For any pair (r,t) add r to the comparison at t. Rearrange the right side as the second observation plus c. Apply the uniform averaging estimate to the fixed draw at (s,a).
-/

theorem bpQBound (M : bpWorld S A) (u v : S → Rat)
    (c : Rat) (h : ∀ t, u t ≤ v t+c)
    (s : S) (a : A) :
    bpQ M u s a ≤ bpQ M v s a+c := by
  apply bpUniform
  intro z
  have := h z.2
  grind

/-!
**Exercise 4.4 · Ordered continuations.** Show that u ≤ v at every state implies Q(u,s,a) ≤ Q(v,s,a) at every input.

**Solution.** Apply Lemma 4.3 with allowance zero. Removing the additive zeros from the hypothesis and conclusion gives exactly the claim. The signed reward can be arbitrarily negative.
-/

theorem bpQMono (M : bpWorld S A) (u v : S → Rat)
    (h : ∀ t, u t ≤ v t) (s : S) (a : A) :
    bpQ M u s a ≤ bpQ M v s a := by
  have b := bpQBound M u v 0 (fun t => by
    have := h t
    grind) s a
  grind

/-!
# 5. Evaluating a policy by its clock

Imagine buying a program that dispatches the repair crew. Its designers specify which action it will take in every possible state and at every remaining time. Before comparing it to a competitor we need a procedure for pricing it. In this chapter we ask what a fixed program earns under a given model. Optimization will enter only after the accounting is settled.

## The index is the time after the decision

A deterministic Markov policy π gives an available action π(k,s) at state s when k steps will remain after this action. At one remaining step its index is zero. At zero remaining steps the policy is never called. The word Markov means here that the current state and this clock suffice to choose the action. A stationary policy is the special case in which the action is independent of the clock.

Fix a terminal payment g. The return J(π,g,n,s) is the expected total reward from n decisions followed by g of the last state. Define this expectation recursively. The zero-step value is g(s). For n+1 steps, take the action π(n,s) and use the n-step value function as the continuation in Q. The policy record includes the authority to take the indicated action in the menu. It contains no assertion about performance.
-/

structure bpPolicy (M : bpWorld S A) where
  act : Nat → S → A
  ok : ∀ k s, bpHas (act k s) (M.menu s)

def bpRun (M : bpWorld S A) (π : bpPolicy M)
    (g : S → Rat) : Nat → S → Rat
  | 0 => g
  | n+1 => fun s =>
    bpQ M (bpRun M π g n) s (π.act n s)

/-!
**Theorem 5.1 · The terminal bill is paid once.** If f(t) ≤ g(t)+c at every terminal state, the n-step return with terminal f is at most the n-step return with terminal g plus c, at every state and under the same policy.

**Proof.** At zero steps this is the bill comparison. Assume it holds at horizon n simultaneously for all possible successors. The two returns at horizon n+1 use the same action because the policy is fixed. Apply the one-step allowance of Lemma 4.3 to those two continuation functions. The inherited allowance is c.
-/

theorem bpRunBound (M : bpWorld S A) (π : bpPolicy M)
    (f g : S → Rat) (c : Rat) (h : ∀ t, f t ≤ g t+c)
    (n : Nat) : ∀ s,
    bpRun M π f n s ≤ bpRun M π g n s+c := by
  induction n with
  | zero => exact h
  | succ n u =>
    intro s
    exact bpQBound M _ _ c u s (π.act n s)

/-!
**Exercise 5.2 · A fixed bonus.** Prove that increasing every terminal value by the same c increases the return by exactly c for every horizon and policy.

**Solution.** Apply the theorem in the forward direction using c as the allowance and in the reverse direction using −c. Both hypotheses are equalities after cancellation. The bounds meet.
-/

theorem bpBonus (M : bpWorld S A) (π : bpPolicy M)
    (g : S → Rat) (c : Rat) (n : Nat) (s : S) :
    bpRun M π (fun x => g x+c) n s =
      bpRun M π g n s+c := by
  let f := fun x => g x+c
  have a := bpRunBound M π f g c (fun _ =>
    Rat.le_refl) n s
  have b := bpRunBound M π g f (-c) (fun x => by
    unfold f
    grind) n s
  change bpRun M π f n s = _
  grind

/-!
## Two phases with separate clocks

The shop sends one controller for the first m shifts and another for the final n. Both count down to the end of their own contract. A combined policy uses the final controller at indices less than n and subtracts n from every other index before consulting the first controller. The subtraction is natural-number subtraction. The test protects the branch in which it is used.

A long run can also be split at the accounting level. Replace the second contract by a terminal bill equal to the expected payment of that contract as a function of the state handed over. This is useful in experiments that change only the first few decisions and keep a long continuation fixed.
-/

def bpJoin {M : bpWorld S A} (π ρ : bpPolicy M)
    (n : Nat) : bpPolicy M where
  act k s := if k < n then ρ.act k s
    else π.act (k-n) s
  ok k s := by
    split
    · exact ρ.ok k s
    · exact π.ok (k-n) s

/-!
**Lemma 5.3 · The final contract.** At any horizon j ≤ n the combined policy with switch n earns exactly the return of the second policy ρ with the same terminal bill.

**Proof.** Induct on j. Both zero-step values equal the bill. For j+1 ≤ n the index j is strictly below the switch, so the action is that of ρ. The induction hypothesis identifies the continuation functions, hence the two scores coincide.
-/

theorem bpFinal (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (n j : Nat) (h : j ≤ n) :
    bpRun M (bpJoin π ρ n) g j = bpRun M ρ g j := by
  induction j with
  | zero => rfl
  | succ j u =>
    rw [bpRun, bpRun, u (by omega)]
    simp only [bpJoin, show j < n by omega, ↓reduceIte]

/-!
**Exercise 5.4 · The handover value.** Prove that the combined run of m+n steps equals the m-step run of π with terminal payment J(ρ,g,n), as functions of the starting state.

**Solution.** Induct on m keeping n fixed. Lemma 5.3 gives the identity when m is zero. At m+1 the first decision index is m+n. It lies above or at the switch, and subtracting n gives m. Substitute the induction hypothesis for the remaining run, then recognize the evaluation rule for π.
-/

theorem bpSplit (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (m n : Nat) :
    bpRun M (bpJoin π ρ n) g (m+n) =
      bpRun M π (bpRun M ρ g n) m := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact bpFinal M π ρ g n n (by omega)
  | succ m u =>
    rw [Nat.succ_add, bpRun, u]
    conv => rhs; rw [bpRun]
    simp only [bpJoin, show ¬m+n < n by omega,
      ↓reduceIte, Nat.add_sub_cancel]

/-!
# 6. Constructing an optimal policy

One could try to optimize a controller separately from each initial state. The result might be a collection of programs with incompatible instructions for the same state midway through a run. We will build one policy that is optimal from every state for every remaining horizon. It will depend on the terminal payment, which stays fixed throughout the construction.

**Figure 6 · Planning backward.** An action value reads the shorter-horizon table. The maximum and the attaining action are recorded together.

## A backward table

Set V(0) equal to g. Having constructed V(n), set V(n+1) equal to B(V(n)). This definition uses the finite menu of Chapter 3 in each state. A program that tabulates values would often cache a layer once and read it many times in the next layer. Our mathematical definition is a recursion on the clock and makes no claim about storage or speed. It permits even an infinite state type, provided each call supplies the finite menu and draw in question.

A greedy policy for this table takes a maximizing action for the scores Q(V(n),s,a) at index n. We define a specific one with the tie rule from Chapter 3. Its score uses the best forecast for the remaining n steps. Calling the action greedy refers to that score, which can favor an immediate expense such as repair.
-/

def bpV (M : bpWorld S A) (g : S → Rat) :
    Nat → S → Rat
  | 0 => g
  | n+1 => bpB M (bpV M g n)

def bpGreedy (M : bpWorld S A) (g : S → Rat) :
    bpPolicy M where
  act k s := bpPick (bpQ M (bpV M g k) s) (M.menu s)
  ok _ _ := bpMember _ _

/-!
**Theorem 6.1 · Upper bound on every policy.** For all horizons n and states s, J(π,g,n,s) ≤ V(n,s) for every deterministic Markov policy π.

**Proof.** Both functions start at g. If the bound holds at horizon n for all states, replacing the continuation of π by V(n) can only improve its current action score. That action is available, so its revised score is at most the maximum over the menu. The resulting bound is V(n+1,s).
-/

theorem bpDominates (M : bpWorld S A) (g : S → Rat)
    (π : bpPolicy M) (n : Nat) :
    ∀ s, bpRun M π g n s ≤ bpV M g n s := by
  induction n with
  | zero => intro s; exact Rat.le_refl
  | succ n u =>
    intro s
    exact Rat.le_trans (bpQMono M _ _ u s (π.act n s))
      (bpMax _ _ _ (π.ok n s))

/-!
**Exercise 6.2 · Verify an arbitrary tie rule.** Suppose a policy π attains the score V(k+1,s) when tested with continuation V(k) at each index k and state s. Show that the entire n-step return function of π equals V(n).

**Solution.** At horizon zero both functions are g. At the next horizon substitute the induction hypothesis into the policy evaluation rule. The given score equality now identifies the functions at each state. Function extensionality finishes that step.
-/

theorem bpAttains (M : bpWorld S A) (g : S → Rat)
    (π : bpPolicy M)
    (h : ∀ k s, bpQ M (bpV M g k) s (π.act k s) =
      bpV M g (k+1) s) (n : Nat) :
    bpRun M π g n = bpV M g n := by
  induction n with
  | zero => rfl
  | succ n u =>
    rw [bpRun, u]
    exact funext (h n)

/-!
## One policy for the entire table

There are two useful parts of an optimality certificate. An upper bound rules out an improvement by a competitor. An instruction attaining the bound tells the engineer how to realize the predicted revenue. Both parts are necessary. Reporting an impressive upper bound is of little use if the repair plan attaining it cannot be implemented.

**Theorem 6.3 · Finite-horizon optimality.** The specific greedy policy earns V(n) at every horizon n. At every n and state s its return is at least that of every deterministic Markov policy with the same bill.

**Proof.** Its chosen score is the score of the tournament winner, which is V(k+1,s) by definition. Exercise 6.2 gives equality for all n. Substitute that equality in the upper bound of Theorem 6.1.
-/

theorem bpOptimal (M : bpWorld S A) (g : S → Rat) :
    (∀ n, bpRun M (bpGreedy M g) g n = bpV M g n) ∧
    (∀ π n s, bpRun M π g n s ≤
      bpRun M (bpGreedy M g) g n s) := by
  have e := bpAttains M g (bpGreedy M g)
    (fun _ _ => rfl)
  refine ⟨e, ?_⟩
  intro π n s
  rw [e n]
  exact bpDominates M g π n s

/-!
An optimizer might report a different table of values U. We can check it against the inputs without asking for the chosen actions. A test of exact Bellman equality is stronger than a ceiling test. The lower side of the equality says that the value at this state really can be obtained from the submitted continuation by an available action.

**Exercise 6.4 · A unique value table.** If U(0) = g and U(k+1) = B(U(k)) for all k, show U(n) = V(n) at every horizon.

**Solution.** Induct on the horizon. Use the submitted terminal equation in the base case. At the induction step insert the identity at layer k into the submitted backup. The result is the defining equation at layer k+1. The argument requires no uniqueness of maximizing actions.
-/

theorem bpUnique (M : bpWorld S A) (g : S → Rat)
    (U : Nat → S → Rat) (z : U 0 = g)
    (h : ∀ k, U (k+1) = bpB M (U k)) (n : Nat) :
    U n = bpV M g n := by
  induction n with
  | zero => exact z
  | succ n u => rw [h, u, bpV]

/-!
# 7. Can extra memory improve a decision?

A technician keeps a log of past repairs. A second technician records only the current state and the clock. A third adds fresh randomization, looking at the log to choose the odds. In a plant with hidden damage the first technician might infer information that the second discards. It would be dangerous to rule out the value of a log without stating what the model assumes about that damage.

Our model supplies the draw D(s,a) conditional on the current state and action, even after a controller has consulted its entire memory and chosen the action at random. Thus any information in the log that predicts an altered transition law would call the model into question. Within this assumption we can give the larger class of controllers a precise comparison with the planner.

## An outer lottery and an inner lottery

Use a memory type H. The controller at memory h, clock index k and state s supplies a finite lottery on actions. Every leaf must be available. Once an action a and a pair (r,t) have been observed, the controller updates its memory by a specified function of h,k,s,a and that pair. For instance the memory could be a list of observations and the update could insert a new record.

The return first takes a mean over the draw for a fixed action, updating the memory separately on every outcome. It then averages these numbers over the action lottery. This order of evaluation keeps the decision from consulting its own future outcome. An extra random signal stored after the decision would require additional modeling of the update rule.
-/

structure bpMemory (M : bpWorld S A) (H : Type) where
  play : H → Nat → S → bpLaw A
  legal : ∀ h k s,
    bpAll (fun a => bpHas a (M.menu s)) (play h k s)
  update : H → Nat → S → A → Rat × S → H

def bpHist (M : bpWorld S A) (p : bpMemory M H)
    (g : S → Rat) : Nat → H → S → Rat
  | 0 => fun _ => g
  | k+1 => fun h s =>
    bpMean (fun a => bpMean (fun z =>
      z.1 + bpHist M p g k (p.update h k s a z) z.2)
      (M.draw s a)) (p.play h k s)

/-!
**Lemma 7.1 · A ceiling on a randomized score.** Let d be an action lottery with every leaf in m. If f(a) ≤ z for each available a, the mean of f under d is at most z.

**Proof.** At a leaf apply the score bound to the recorded membership. At a fork use the two child bounds, multiply by their respective nonnegative weights and add. The two weighted copies of z sum to z.
-/

theorem bpRandomCeiling (d : bpLaw A) (m : bpMenu A)
    (f : A → Rat) (z : Rat)
    (ok : bpAll (fun a => bpHas a m) d)
    (bound : ∀ a, bpHas a m → f a ≤ z) :
    bpMean f d ≤ z := by
  induction d with
  | leaf a => exact bound a ok
  | fork p lo hi l r u v =>
    rw [bpAll] at ok
    have a := Rat.mul_le_mul_of_nonneg_left (u ok.1) lo
    have b := Rat.mul_le_mul_of_nonneg_left (v ok.2)
      (show 0 ≤ 1-p by grind)
    rw [bpMean]
    grind

/-!
To represent a deterministic policy in this class, take one memory symbol and always return the leaf with the prescribed action. Write that symbol as the sole member of Unit.
-/

def bpEmbed {M : bpWorld S A} (π : bpPolicy M) :
    bpMemory M Unit where
  play _ k s := .leaf (π.act k s)
  legal _ k s := π.ok k s
  update _ _ _ _ _ := ()

/-!
**Exercise 7.2 · Include the old controller.** Show that the return function from the sole memory under this embedding equals the original policy evaluation at every horizon.

**Solution.** At zero steps both use the bill. At a positive horizon the outer lottery evaluates at a single action. Every update returns the same memory symbol. Substituting the induction hypothesis for the continuation gives Q with the original policy's action and return.
-/

theorem bpEmbedded (M : bpWorld S A) (π : bpPolicy M)
    (g : S → Rat) (n : Nat) :
    bpHist M (bpEmbed π) g n () = bpRun M π g n := by
  induction n with
  | zero => rfl
  | succ n u =>
    funext s
    change bpQ M (bpHist M (bpEmbed π) g n ())
      s (π.act n s) = _
    rw [u]
    rfl

/-!
## A bound uniform in the memory

The induction must control every future log. If its hypothesis held only at an empty log, the next update could invalidate it immediately. In particular the future log may be correlated with the observed payment. Bounding the continuation separately at each pair avoids any claim of independence.

**Theorem 7.3 · Memory and randomization.** The return under any such controller at any initial memory, state and finite horizon is at most V at that state and horizon.

**Proof.** The terminal comparison is equality. For horizon n+1 use Lemma 7.1 on the outer lottery. Fix any available action. On each outcome of its draw the continuation with updated memory is bounded by V(n) at the successor by induction. Adding the observed reward and averaging bounds the inner mean by Q with that continuation. Taking the menu maximum gives the required ceiling on every available action.
-/

theorem bpHistBound (M : bpWorld S A) (p : bpMemory M H)
    (g : S → Rat) (n : Nat) :
    ∀ h s, bpHist M p g n h s ≤ bpV M g n s := by
  induction n with
  | zero => intro h s; exact Rat.le_refl
  | succ n u =>
    intro h s
    rw [bpHist]
    apply bpRandomCeiling _ _ _ _ (p.legal h n s)
    intro a ha
    apply Rat.le_trans _ (bpMax (M.menu s)
      (bpQ M (bpV M g n) s) a ha)
    have e := bpUniform (M.draw s a)
      (fun z => z.1 + bpHist M p g n
        (p.update h n s a z) z.2)
      (fun z => z.1 + bpV M g n z.2) 0 (by
        intro z
        have := u (p.update h n s a z) z.2
        grind)
    unfold bpQ
    grind

/-!
**Exercise 7.4 · The least universal ceiling.** At fixed n and s, prove that a rational z bounds the return for every memory type, controller and starting memory exactly when V(n,s) ≤ z.

**Solution.** The theorem gives one implication by transitivity. In the other direction choose the single-symbol memory and the embedding of the greedy policy. Exercise 7.2 and Theorem 6.3 give its return as V(n,s). This one controller forces the proposed ceiling to be high enough.
-/

theorem bpLeast (M : bpWorld S A) (g : S → Rat)
    (n : Nat) (s : S) (z : Rat) :
    (∀ (T : Type) (p : bpMemory M T) (h : T),
      bpHist M p g n h s ≤ z) ↔ bpV M g n s ≤ z := by
  constructor
  · intro b
    have a := b Unit (bpEmbed (bpGreedy M g)) ()
    rw [bpEmbedded, (bpOptimal M g).1] at a
    exact a
  · intro b T p h
    exact Rat.le_trans (bpHistBound M p g n h s) b

/-!
# 8. A machine worth repairing

We can now settle the question about taking a machine out of service. At full speed a shift produces 4, and the machine stays at full speed. At low speed a productive shift yields 1 and leaves the machine slow. The other available action at low speed uses the shift for a repair. The payment is then zero, and a fair draw determines whether the repair succeeds. An unsuccessful attempt leaves the machine slow. There is no terminal payment.

**Figure 8 · Two production states.** Production preserves speed. At low speed, repair gives equal chances of remaining slow and becoming fast.

This model deliberately grants the shop no improvement in its success rate after several attempts. If the technician learns from previous repairs, the transition mechanism would need a state variable recording that experience. The present example isolates the effect of the remaining time.

## A two-entry Bellman table

Encode full speed as true and low speed as false. The true action attempts repair, the false action produces. Write G(k) and L(k) for the values at full and low speed with k shifts left. We will use the difference G(k)−L(k) to decide which entry in the slow machine's menu wins. The difference compares the value of a successful repair to the value of a failed repair after the current shift.
-/

def bpPlant : bpWorld Bool Bool where
  menu s := if s then .tip false
    else .pair (.tip false) (.tip true)
  draw s a := if s then .leaf (4,true)
    else if a then .fork (1/2) (by grind) (by grind)
      (.leaf (0,true)) (.leaf (0,false))
    else .leaf (1,false)

def bpMachine := bpV bpPlant (fun _ => 0)

/-!
**Lemma 8.1 · A repair threshold.** At a continuation with full-speed value x and low-speed value y, the full-speed backup is 4+x. The low-speed backup is 1+y if x−y ≤ 2 and (x+y)/2 otherwise.

**Proof.** Production at full speed is the sole available action there. At low speed the production and repair scores are 1+y and (x+y)/2. The latter is at most the former precisely when x−y ≤ 2. Production is the left action in the tournament, so equality uses that branch.
-/

theorem bpThreshold (v : Bool → Rat) :
    bpB bpPlant v true = 4+v true ∧
    bpB bpPlant v false =
      (if v true-v false ≤ 2 then 1+v false
        else (v true+v false)/2) := by
  simp only [bpB, bpTop, bpPick, bpQ, bpPlant, bpMean,
    Bool.false_eq_true, ↓reduceIte]
  grind [bpMean]

/-!
**Exercise 8.2 · A short maintenance contract.** Compute both values at horizons one and two. Which comparison changes at the second decision horizon?

**Solution.** With continuation zero, production gives the two values 4 and 1. Their difference is 3. Now the test at a slow machine favors repair. The next full-speed value is 8 and the new low-speed value is (4+1)/2 = 5/2. The last shift calls for production. With two shifts left the planner orders a repair. The formal statement checks both instructions as well as all four entries.
-/

theorem bpTwoShifts :
    bpMachine 1 true = 4 ∧ bpMachine 1 false = 1 ∧
    bpMachine 2 true = 8 ∧ bpMachine 2 false = 5/2 ∧
    (bpGreedy bpPlant (fun _ => 0)).act 0 false = false ∧
    (bpGreedy bpPlant (fun _ => 0)).act 1 false = true := by
  have a := bpThreshold (fun _ => 0)
  have b := bpThreshold (bpMachine 1)
  change bpMachine 1 true = 4+0 ∧
    bpMachine 1 false =
      (if (0:Rat)-0 ≤ 2 then 1+0 else (0+0)/2) at a
  change bpMachine 2 true = 4+bpMachine 1 true ∧
    bpMachine 2 false = _ at b
  have pick (v : Bool → Rat) :
      bpPick (bpQ bpPlant v false) (bpPlant.menu false) =
        (if v true-v false ≤ 2 then false else true) := by
    simp only [bpPick, bpQ, bpPlant, bpMean,
      Bool.false_eq_true, ↓reduceIte]
    grind [bpMean]
  have first := pick (bpMachine 0)
  have second := pick (bpMachine 1)
  change _ = (if (0 : Rat)-0 ≤ 2 then false else true) at first
  change _ ∧ _ ∧ _ ∧ _ ∧
    bpPick (bpQ bpPlant (bpMachine 0) false)
      (bpPlant.menu false) = false ∧
    bpPick (bpQ bpPlant (bpMachine 1) false)
      (bpPlant.menu false) = true
  rw [first, second]
  grind

/-!
## An invariant for all contract lengths

Evaluating the first hundred entries might suggest that the repair rule never switches back. A useful inductive quantity here is a bounded interval for the value difference. Its lower endpoint must keep repair attractive, and its upper endpoint must tolerate one more successful shift at full speed. Looking only at G and L separately would make the interval choice less apparent because each value can grow with the horizon.

**Theorem 8.3 · The persistent incentive.** For every k the difference G(k+1)−L(k+1) lies between 3 and 8 inclusive. At the following horizon k+2 the low-speed value is (G(k+1)+L(k+1))/2.

**Proof.** At horizon one the difference is 3. Whenever the difference d lies in the interval, it exceeds 2. Lemma 8.1 selects the repair score at the next horizon. Subtract this score from the full-speed backup 4+G to get 4+d/2. For 3 ≤ d ≤ 8 the new difference again belongs to the interval. Induction proves the invariant and the threshold rule supplies the asserted value.
-/

theorem bpIncentive (k : Nat) :
    let d := bpMachine (k+1) true - bpMachine (k+1) false
    3 ≤ d ∧ d ≤ 8 ∧ bpMachine (k+2) false =
      (bpMachine (k+1) true+bpMachine (k+1) false)/2 := by
  have step (j : Nat) :
      bpMachine (j+1) true = 4+bpMachine j true ∧
      bpMachine (j+1) false =
        (if bpMachine j true-bpMachine j false ≤ 2
          then 1+bpMachine j false
          else (bpMachine j true+bpMachine j false)/2) :=
    bpThreshold (bpMachine j)
  induction k with
  | zero =>
    have a := bpTwoShifts
    grind
  | succ k u =>
    have a := step (k+1)
    have b := step (k+2)
    grind

/-!
A policy that knows only the speed, with the same rule for every remaining time, has a harder task. At low speed it must choose between the single productive shift and the chance to change tomorrow's condition. We can test the impossibility of a common optimum with just two very short contracts.

**Exercise 8.4 · The cost of ignoring the clock.** Suppose a deterministic policy takes the same low-speed action at indices 0 and 1. Show that it cannot attain both low-speed optima at horizons one and two.

**Solution.** To earn 1 in the last shift a slow machine must produce. The assumed equality of instructions forces production with two shifts left as well. This leaves the machine slow with one shift to go. Its two-shift return is therefore 2, strictly below 5/2. The contradiction uses no instruction at full speed.
-/

theorem bpClock (π : bpPolicy bpPlant)
    (h : π.act 1 false = π.act 0 false) :
    let J := bpRun bpPlant π (fun _ => 0)
    ¬ (J 1 false = bpMachine 1 false ∧
      J 2 false = bpMachine 2 false) := by
  intro J e
  have a := bpTwoShifts
  unfold J at e
  rcases e with ⟨e,f⟩
  cases b : π.act 0 false with
  | false =>
    change bpQ bpPlant (J 1) false (π.act 1 false) = _ at f
    rw [h, b] at f
    change 1+bpRun bpPlant π (fun _ => 0) 1 false =
      bpMachine 2 false at f
    grind
  | true =>
    change bpQ bpPlant (fun _ => 0) false (π.act 0 false) =
      _ at e
    rw [b] at e
    simp only [bpQ, bpPlant, bpMean,
      Bool.false_eq_true, ↓reduceIte] at e
    grind

/-!
# 9. Performance gaps along a trajectory

A planner finds that a controller leaves three units on the table in a particular state. How much should the operator worry? If a rollout never reaches the state with the relevant time remaining, that particular error will not sap the initial return. The frequency of visits depends on the controller. A calculation of the loss has to say whose trajectory is being averaged.

## A second account on the same transitions

Fix a policy π and a signed charge c(k,s) assessed before the draw at index k. Let A(π,c,n,s) be the expected sum of those charges along the policy's n-step trajectory. Its recursion starts at zero and adds the current charge to the mean future account, using the policy's action in the draw. The rewards already present in the draw are ignored in this account. A negative charge is a credit.

A useful choice starts with a proposed table U of values. The debit at index k in state s is U(k+1,s) minus the score of the policy's action evaluated with continuation U(k). Calling this number a debit fixes the orientation. Overestimating the value of following π gives a positive debit at that step.
-/

def bpAccount (M : bpWorld S A) (π : bpPolicy M)
    (c : Nat → S → Rat) : Nat → S → Rat
  | 0 => fun _ => 0
  | k+1 => fun s => c k s +
    bpMean (fun z => bpAccount M π c k z.2)
      (M.draw s (π.act k s))

def bpDebit (M : bpWorld S A) (π : bpPolicy M)
    (U : Nat → S → Rat) (k : Nat) (s : S) : Rat :=
  U (k+1) s - bpQ M (U k) s (π.act k s)

/-!
**Lemma 9.1 · Cancel the immediate reward.** For any u,v and fixed s,a, the difference Q(u,s,a)−Q(v,s,a) is the mean of u(t)−v(t) under the draw at (s,a).

**Proof.** Use the mean of the difference from Chapter 2 for the two observations r+u(t) and r+v(t). Subtract them on each pair. Both contain the same r so the observation reduces to the continuation difference.
-/

theorem bpCancel (M : bpWorld S A) (u v : S → Rat)
    (s : S) (a : A) :
    bpQ M u s a - bpQ M v s a =
      bpMean (fun z => u z.2-v z.2) (M.draw s a) := by
  unfold bpQ
  rw [← bpMinus]
  congr 1
  funext z
  grind

/-!
**Exercise 9.2 · Nonnegative charges.** Prove that nonnegative charges at every index and state give a nonnegative account at any horizon and starting state.

**Solution.** The empty account is zero. For the next step, compare the zero observation to the previous account at the successor using the induction hypothesis. The zero mean is zero by the constant rule. Adding the nonnegative current charge preserves nonnegativity.
-/

theorem bpAccountPos (M : bpWorld S A) (π : bpPolicy M)
    (c : Nat → S → Rat) (h : ∀ k s, 0 ≤ c k s)
    (n : Nat) : ∀ s, 0 ≤ bpAccount M π c n s := by
  induction n with
  | zero => intro s; exact Rat.le_refl
  | succ n u =>
    intro s
    have a := bpUniform (M.draw s (π.act n s))
      (fun _ => 0) (fun z => bpAccount M π c n z.2)
      0 (fun z => by have := u z.2; grind)
    rw [bpConst] at a
    have b := h n s
    rw [bpAccount]
    grind

/-!
## A telescoping identity in expectation

Think of U as a prediction of the value of the run. Each debit compares a current prediction to the conditional mean of a reward plus the next prediction. One might try to cancel the two predictions on each realized path. That would confuse a conditional mean with the random quantity it forecasts. Instead we cancel after averaging over the next outcome, starting at the very last step.

**Theorem 9.3 · Account for the entire discrepancy.** If U(0) = g, the expected sum of the debits of U along π is U(n,s)−J(π,g,n,s) for every n and s.

**Proof.** At zero steps the terminal entries cancel. For n+1 steps substitute the induction identity into the mean future account. By Lemma 9.1 this mean is Q with U(n) minus Q with J(π,g,n), both at the current policy action. The first term cancels the negative score in the current debit. The remaining score is precisely the policy evaluation for n+1 steps.
-/

theorem bpTelescope (M : bpWorld S A) (π : bpPolicy M)
    (U : Nat → S → Rat) (g : S → Rat) (z : U 0 = g)
    (n : Nat) : ∀ s,
    bpAccount M π (bpDebit M π U) n s =
      U n s - bpRun M π g n s := by
  induction n with
  | zero =>
    intro s
    rw [bpAccount, bpRun, z]
    grind
  | succ n u =>
    intro s
    rw [bpAccount, bpRun]
    simp only [u]
    rw [← bpCancel]
    unfold bpDebit
    grind

/-!
For the optimal table the debit is the best score minus the chosen score. Imagine now two installed programs, π and ρ. Even without an optimal table we can use the value of ρ as the reference. The local debit then compares two choices with a common continuation, the future behavior of ρ.

**Exercise 9.4 · A performance difference formula.** Using the return table of ρ for U, prove that the account of its debits along π equals the return of ρ minus the return of π.

**Solution.** At horizon zero the return table of ρ is g. Apply Theorem 9.3 to this table. The controller inside the account is π, as specified by the formula. This distinction matters whenever the controllers visit different states.
-/

theorem bpPerformance (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (n : Nat) (s : S) :
    bpAccount M π (bpDebit M π (bpRun M ρ g)) n s =
      bpRun M ρ g n s - bpRun M π g n s :=
  bpTelescope M π _ g rfl n s

/-!
# 10. Potential shaping and the terminal bill

A designer rewards a robot for climbing toward its destination. The original objective pays only on delivery. To give the robot more frequent feedback, the designer assigns a number Φ(s) to each state and adds Φ(t)−Φ(s) on a transition from s to t. What stops an agent from earning a large bonus for ending partway up the hill with the parcel still in its hands?

The terminal payment is part of the objective. In a finite episode we can remove the final potential from that payment. The next results show exactly what this adjustment buys. They apply to the undiscounted objective. A change of discount convention would change the accounting.

## Change the observation, keep the draw

To transform an experiment by a function F, replace every output x by F(x), leaving the forks and weights alone. We use this operation with F(r,t) = (r+Φ(t)−Φ(s),t) at the current state s. The new model has the same menu and the same next state on corresponding leaves. The adjusted terminal bill at t is g(t)−Φ(t).
-/

def bpMap (F : X → Y) : bpLaw X → bpLaw Y
  | .leaf x => .leaf (F x)
  | .fork p l h a b =>
    .fork p l h (bpMap F a) (bpMap F b)

def bpShape (M : bpWorld S A) (φ : S → Rat) :
    bpWorld S A where
  menu := M.menu
  draw s a := bpMap
    (fun z => (z.1+φ z.2-φ s,z.2)) (M.draw s a)

def bpLess (v φ : S → Rat) := fun t => v t - φ t

/-!
**Lemma 10.1 · A transformed lottery.** Reading f on the outputs of a lottery transformed by F gives the same mean as reading x mapped to f(F(x)) on the original lottery.

**Proof.** Each leaf evaluates to the same number by construction. At a fork apply the two induction equations inside the unchanged weighted sum.
-/

theorem bpRead (F : X → Y) (f : Y → Rat) (d : bpLaw X) :
    bpMean f (bpMap F d) = bpMean (fun x => f (F x)) d := by
  induction d with
  | leaf => rfl
  | fork p lo hi l r u v =>
    rw [bpMap, bpMean, u, v]
    rfl

/-!
**Exercise 10.2 · What remains after one step?** Compute the transformed action score at continuation v−Φ. Show it is the original score at v minus Φ(s).

**Solution.** Pull the reading back to the original draw. At a pair (r,t), the added Φ(t) cancels the terminal deduction there, leaving r+v(t)−Φ(s). The mean of this difference is the original score minus the mean of a constant. Use Lemma 1.1.
-/

theorem bpShapeQ (M : bpWorld S A) (v φ : S → Rat)
    (s : S) (a : A) :
    bpQ (bpShape M φ) (bpLess v φ) s a =
      bpQ M v s a - φ s := by
  unfold bpQ
  simp only [bpShape, bpRead, bpLess]
  have e : (fun z : Rat × S =>
      z.1+φ z.2-φ s+(v z.2-φ z.2)) =
      (fun z => z.1+v z.2-φ s) := by
    funext z
    grind
  rw [e, bpMinus (M.draw s a) (fun z => z.1+v z.2)
    (fun _ => φ s), bpConst]

/-!
## An exact statement for each policy

Since the transformed model has the same menu as M, a policy can be copied without recalculating a single action. The formal type of a policy mentions the model for which its membership checks were made. We record the copy explicitly so the proof also checks that those certificates still apply.
-/

def bpCopy {M : bpWorld S A} (π : bpPolicy M)
    (φ : S → Rat) : bpPolicy (bpShape M φ) where
  act := π.act
  ok := π.ok

/-!
**Theorem 10.3 · Potential shaping with a boundary correction.** For any deterministic policy, the transformed return with terminal g−Φ is its original return minus Φ of the starting state. In particular the difference between the returns of two copied policies at the same starting state equals the original difference.

**Proof.** At horizon zero the formula is the definition of the adjusted bill. At horizon n+1 use the induction equality of continuation functions, then Exercise 10.2 at the common action. Each policy loses the same Φ(s) from its return. Subtracting their returns cancels that term.
-/

theorem bpBoundary (M : bpWorld S A) (g φ : S → Rat)
    (n : Nat) :
    let T := fun π : bpPolicy M =>
      bpRun (bpShape M φ) (bpCopy π φ) (bpLess g φ) n
    (∀ π, T π = bpLess (bpRun M π g n) φ) ∧
    (∀ π ρ s, T π s - T ρ s =
      bpRun M π g n s - bpRun M ρ g n s) := by
  intro T
  have h (π : bpPolicy M) :
      T π = bpLess (bpRun M π g n) φ := by
    unfold T
    induction n with
    | zero => rfl
    | succ n u =>
      funext s
      rw [bpRun, u]
      exact bpShapeQ M _ _ s (π.act n s)
  refine ⟨h, ?_⟩
  intro π ρ s
  rw [h, h]
  unfold bpLess
  grind

/-!
Consider again the stock from Chapter 4. Take the original terminal bill to be zero. Selling pays 4 while storing the stock costs 1. Now the designer values a stocked store at 12 and an empty one at 0 for the purpose of shaping, and forgets to adjust the zero terminal bill. Compare the actions on one shift.

**Exercise 10.4 · Reversing the preference.** Prove that selling strictly beats waiting at the original zero bill, while waiting strictly beats selling under the specified shaping if the terminal bill is left at zero.

**Solution.** The original scores are 4 and −1. In the shaped calculation an unadjusted zero bill is the corrected version of a bill equal to the potential. So take the Chapter 4 scores 4 and 5 and subtract the starting potential 12 from each. The results are −8 and −7. The final comparison has reversed.
-/

theorem bpOmit :
    let φ : Bool → Rat := fun s => if s then 12 else 0
    let f := fun _ : Bool => (0 : Rat)
    bpQ bpStock f true false < bpQ bpStock f true true ∧
    bpQ (bpShape bpStock φ) f true true <
      bpQ (bpShape bpStock φ) f true false := by
  intro φ f
  constructor
  · simp only [f, bpQ, bpStock, bpMean, Bool.false_eq_true,
      ↓reduceIte]
    grind
  · have e : f = bpLess φ φ := by
      funext s
      unfold bpLess f
      grind
    rw [e, bpShapeQ, bpShapeQ]
    have h := bpWait
    unfold φ
    grind

/-!
# 11. Envelopes for the Bellman operator

Two engineers send forecasts for every state of the machine. The second forecasts higher revenue at every state. At one state, however, it recommends a different action. Can the comparison between the forecasts survive the fact that the two optimizers switch instructions? The question appears in error analysis when a small change of the data moves a score across a tie.

An envelope is a pair of inequalities known to contain a quantity of interest. The useful feature here is that we need only one action from one side of an inequality to compare two maxima. We can therefore carry a one-sided estimate through a change in the winning action. To bound the other side we may need a different witness.

## Comparing two menus

Allow the second shop to have additional equipment. Every action of the first shop must be available at the second shop for the comparison below. The second shop may have more options. There is no control on the values of actions that occur only in the second menu. They could make a reverse comparison impossible.

**Theorem 11.1 · Compare maxima with an allowance.** Suppose that whenever a occurs in menu m it also occurs in menu r and f(a) ≤ g(a)+c. Then Top(m,f) ≤ Top(r,g)+c.

**Proof.** Take the winner in menu m for scores f. It is available in m, so it belongs to r and satisfies the given bound. Its g score is at most the winning score in r. Add c and chain the two comparisons. The proof never asks if the two winners coincide.
-/

theorem bpMenuBound (m r : bpMenu A) (f g : A → Rat)
    (c : Rat) (h : ∀ a, bpHas a m →
      bpHas a r ∧ f a ≤ g a+c) :
    bpTop m f ≤ bpTop r g+c := by
  obtain ⟨a,b⟩ := h _ (bpMember m f)
  have t := bpMax r g _ a
  change f (bpPick f m) ≤ _
  grind

/-!
**Exercise 11.2 · One Bellman step.** Given u(t) ≤ v(t)+c for all states, show that B(u)(s) ≤ B(v)(s)+c in the same world for all s.

**Solution.** Both menus are the same. Each pair of action scores has the comparison with allowance c by Lemma 4.3. Apply Theorem 11.1 at each state. In particular this works with a negative c, a useful choice for propagating a strict improvement of known size.
-/

theorem bpBStep (M : bpWorld S A) (u v : S → Rat)
    (c : Rat) (h : ∀ t, u t ≤ v t+c) (s : S) :
    bpB M u s ≤ bpB M v s+c := by
  exact bpMenuBound _ _ _ _ c (fun a ha =>
    ⟨ha, bpQBound M u v c h s a⟩)

/-!
## Error in a level and error in a difference

Suppose an estimator reports every forecast in a different currency convention that adds a fixed amount to all values. Its forecasts could be far from the original values while the differences between states are perfectly calibrated. In planning one often compares these differences. The incentive to repair, for example, depended on the forecast of full speed relative to low speed.

For functions f and g on a state space, let l and u be any rational endpoints such that f(t)−g(t) belongs to the interval from l to u for all t. Such endpoints can be supplied as estimates without searching the state space for actual extremes. We can propagate them to values after any number of Bellman steps.

**Theorem 11.3 · A terminal envelope at every horizon.** Suppose l ≤ f(t)−g(t) ≤ u for all t. At every n and s the value with terminal f minus the value with terminal g lies in the same interval.

**Proof.** Prove first that a directional allowance c between two terminal functions persists for n steps. At zero steps use the given allowance. If it persists for n steps, Exercise 11.2 gives the estimate at step n+1. Apply this argument first to f and g with c = u, then in reverse order with c = −l. Rearrange the resulting comparisons.
-/

theorem bpEnvelope (M : bpWorld S A) (f g : S → Rat)
    (l u : Rat) (h : ∀ t, l ≤ f t-g t ∧ f t-g t ≤ u)
    (n : Nat) (s : S) :
    l ≤ bpV M f n s-bpV M g n s ∧
      bpV M f n s-bpV M g n s ≤ u := by
  have step (v w : S → Rat) (c : Rat)
      (e : ∀ t, v t ≤ w t+c) (k : Nat) :
      ∀ t, bpV M v k t ≤ bpV M w k t+c := by
    induction k with
    | zero => exact e
    | succ k a => exact bpBStep M _ _ _ a
  have a := step f g u (fun t => by
    have := h t
    grind) n s
  have b := step g f (-l) (fun t => by
    have := h t
    grind) n s
  grind

/-!
The width of the terminal error interval is u−l. This quantity is unchanged by adding a common constant to the interval endpoints. An error of exactly the same size in every state gives width zero. The next estimate makes that cancellation explicit in a comparison of two states.

**Exercise 11.4 · A bound on relative values.** At arbitrary states s and t, compare the value difference from s to t under terminal f with the same difference under terminal g. Under the preceding hypotheses show that the first difference exceeds the second by at most u−l.

**Solution.** The change at s is at most u. The change at t is at least l and occurs with a minus sign. Subtract and regroup terms by terminal function. Exchanging the states would give the estimate in the opposite direction as well.
-/

theorem bpWidth (M : bpWorld S A) (f g : S → Rat)
    (l u : Rat) (h : ∀ t, l ≤ f t-g t ∧ f t-g t ≤ u)
    (n : Nat) (s t : S) :
    bpV M f n s-bpV M f n t ≤
      bpV M g n s-bpV M g n t + (u-l) := by
  have a := (bpEnvelope M f g l u h n s).2
  have b := (bpEnvelope M f g l u h n t).1
  grind

/-!
# 12. Certifying a table of guesses

The crew has built a table of values from simulation. No one has enough time to recompute the full planning problem from scratch, but an independent team can bound the error in one backup of every submitted layer. We want the most those checks imply about the final answer. A small residual at one layer alone will say little if the preceding layer was arbitrary.

**Figure 12 · An envelope of values.** A narrower inner band can serve as the input to a bound for the preceding decision. The center line represents the estimate.

A Bellman residual is the difference between a proposed entry U(k+1,s) and B(U(k))(s). Both operands come from the submission and the model. The unknown optimum is absent from this test. If the state space is large, obtaining uniform residual bounds can itself be the hard statistical or computational problem. Here the estimates are assumptions to be supplied and checked for the application at hand.

## Keep the clock on the errors

Given a rational sequence e, define its budget S(e,n) as the sum of the entries of indices zero through n−1. The empty budget is zero. The value at index n corresponds to the backup for n+1 steps. We allow signed errors so that a known improvement at one layer may be kept in the estimate.
-/

def bpBudget (e : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => bpBudget e n + e n

/-!
**Lemma 12.1 · Combine two accounts.** For sequences x and y, the budget for their pointwise sum at n equals the sum of the two budgets at n.

**Proof.** At zero the sum of two empty budgets is zero. At n+1 separate the last summand and use induction on the preceding terms. Regroup each earlier budget with its own final entry.
-/

theorem bpBudgetAdd (x y : Nat → Rat) (n : Nat) :
    bpBudget (fun k => x k+y k) n =
      bpBudget x n + bpBudget y n := by
  induction n with
  | zero => simp only [bpBudget]; grind
  | succ n h => simp only [bpBudget, h]; grind

/-!
Suppose we are given two competing tables U and W. An upper bound on U−W calls for a bound on how far U can be above its own backup and how far W can be below its own backup. These errors are generally different. At the boundary suppose U(0) is at most W(0)+b.

**Proposition 12.2 · Compare submitted tables.** If U(k+1) ≤ B(U(k))+x(k) and B(W(k)) ≤ W(k+1)+y(k) throughout, with the stated boundary comparison, then U(n) ≤ W(n)+b+S(x,n)+S(y,n) everywhere.

**Proof.** At n = 0 both budgets vanish. Assume the bound at n and pass the total allowance b+S(x,n)+S(y,n) through one backup using Exercise 11.2. Place the submitted upper estimate for U(n+1) before this comparison and the estimate involving W(n+1) after it. Absorb x(n) and y(n) into their respective budgets.
-/

theorem bpAccum (M : bpWorld S A)
    (U W : Nat → S → Rat) (x y : Nat → Rat) (b : Rat)
    (z : ∀ s, U 0 s ≤ W 0 s+b)
    (a : ∀ k s, U (k+1) s ≤ bpB M (U k) s+x k)
    (d : ∀ k s, bpB M (W k) s ≤ W (k+1) s+y k)
    (n : Nat) : ∀ s, U n s ≤ W n s+b+
      bpBudget x n+bpBudget y n := by
  induction n with
  | zero =>
    intro s
    have := z s
    simp only [bpBudget]
    grind
  | succ n h =>
    intro s
    have p := bpBStep M (U n) (W n)
      (b+bpBudget x n+bpBudget y n) (fun t => by
        have := h t
        grind) s
    have q := a n s
    have r := d n s
    simp only [bpBudget]
    grind

/-!
## Apply the check without knowing the optimum

For a table starting at the correct bill we can compare against the optimal table in both directions. The unknown table participates only in the proof. Its residual is zero by construction. The submitted table can have quite different budgets for overestimation and underestimation.

**Exercise 12.3 · Separate the signs.** Let U(0) = g. Suppose U(k+1) ≤ B(U(k))+x(k) and B(U(k)) ≤ U(k+1)+y(k) everywhere. Prove U(n) ≤ V(n)+S(x,n) and V(n) ≤ U(n)+S(y,n) at every state.

**Solution.** Apply Proposition 12.2 to U and V with the second error sequence zero. Reverse the tables and use a zero first error sequence. Both initial allowances are zero. The identity for V supplies the zero residuals, and induction gives zero for every budget of the zero sequence.
-/

theorem bpCheck (M : bpWorld S A) (U : Nat → S → Rat)
    (g : S → Rat) (x y : Nat → Rat) (z : U 0 = g)
    (a : ∀ k s, U (k+1) s ≤ bpB M (U k) s+x k)
    (d : ∀ k s, bpB M (U k) s ≤ U (k+1) s+y k)
    (n : Nat) (s : S) :
    U n s ≤ bpV M g n s+bpBudget x n ∧
    bpV M g n s ≤ U n s+bpBudget y n := by
  let o := fun _ : Nat => (0 : Rat)
  have e : bpBudget o n = 0 := by
    induction n with
    | zero => rfl
    | succ n h => rw [bpBudget, h]; unfold o; grind
  have t (k : Nat) (i : S) :
      bpV M g (k+1) i = bpB M (bpV M g k) i := rfl
  have u := bpAccum M U (bpV M g) x o 0
    (by intro i; rw [z, bpV]; grind) a
    (by intro k i; rw [t]; unfold o; grind) n s
  have v := bpAccum M (bpV M g) U o y 0
    (by intro i; rw [z, bpV]; grind)
    (by intro k i; rw [t]; unfold o; grind) d n s
  grind

/-!
A verifier might hope to discount the early errors because later layers overwrite the old forecasts. Test this proposal on a forecast error that has the same value in every state of a layer. A constant offset cannot change which action looks best, yet it can affect the reported value of every initial state.

**Exercise 12.4 · No loss in the cumulative bound.** Fix e and put U(k,s) = V(k,s)+S(e,k). Show that the residual at every state and index k is exactly e(k).

**Solution.** Hold k fixed and use terminal functions U(k) and V(k) for a one-step planning problem. Their difference is the constant S(e,k). Theorem 11.3 with both endpoints equal to this constant shows their backups differ by the same amount. Subtract from U(k+1) and use the budget recursion. Exactly the last term survives.
-/

theorem bpTight (M : bpWorld S A) (g : S → Rat)
    (e : Nat → Rat) (k : Nat) (s : S) :
    let U := fun n t => bpV M g n t+bpBudget e n
    U (k+1) s - bpB M (U k) s = e k := by
  intro U
  have a := bpEnvelope M (U k) (bpV M g k)
    (bpBudget e k) (bpBudget e k)
    (by intro t; unfold U; grind) 1 s
  change bpBudget e k ≤ bpB M (U k) s -
    bpV M g (k+1) s ∧ bpB M (U k) s -
    bpV M g (k+1) s ≤ bpBudget e k at a
  change bpV M g (k+1) s + bpBudget e (k+1) - _ = _
  rw [bpBudget]
  grind

/-!
# 13. Choosing with approximate scores

A model supplies estimates of action values. The policy always takes a winning estimate. How far can its return fall below the optimal return? The issue is easy to miss if one inspects only the chosen action. Its estimate could be accurate even while the estimate of a better instruction is much too low.

Write f(a) for the score that ought to be maximized and w(a) for its estimate. Assume that on available actions f(a) ≤ w(a)+x and w(a) ≤ f(a)+y. The first allowance protects an overlooked action and the second controls unwarranted enthusiasm for the selected action. As in the previous chapter both checks must describe the model and time at which the claim is to be used.

## A comparison with a moving winner

**Lemma 13.1 · The cost of a noisy choice.** For the two score tables just described, Top(m,f) ≤ f(b)+x+y where b is the winner chosen by Pick under w.

**Proof.** Use Theorem 11.1 on the same menu with allowance x. This bounds the winning true score by the winning estimate plus x. Apply the second comparison to the estimated winner, which belongs to the menu. Collect both allowances.
-/

theorem bpNoisy (m : bpMenu A) (f w : A → Rat)
    (x y : Rat)
    (h : ∀ a, bpHas a m → f a ≤ w a+x ∧ w a ≤ f a+y) :
    bpTop m f ≤ f (bpPick w m)+x+y := by
  have p := bpMenuBound m m f w x (fun a ha =>
    ⟨ha, (h a ha).1⟩)
  have q := (h _ (bpMember m w)).2
  unfold bpTop at p ⊢
  grind

/-!
An error in the winning score need not produce an error in the instruction. A maintenance decision with a large enough advantage can survive sizeable forecast errors. The right measure here is the true score difference between the preferred action and every competitor.

**Exercise 13.2 · A strict margin.** Let a be available and suppose that for every other available b we have f(b)+x+y < f(a). Under the two estimates above show that Pick under w returns a.

**Solution.** If the winner were different, the margin assumption at that available winner would place its true score plus x+y strictly below f(a). By Lemma 13.1 that same sum bounds Top(m,f), which is at least f(a). These two requirements are inconsistent.
-/

theorem bpMargin (m : bpMenu A) (f w : A → Rat)
    (x y : Rat)
    (h : ∀ a, bpHas a m → f a ≤ w a+x ∧ w a ≤ f a+y)
    (a : A) (ha : bpHas a m)
    (d : ∀ b, bpHas b m → b ≠ a → f b+x+y < f a) :
    bpPick w m = a := by
  have p := bpNoisy m f w x y h
  have q := bpMax m f a ha
  have r := d _ (bpMember m w)
  grind

/-!
## A return guarantee for an estimated policy

At each clock index k and state s let w(k,s) be the estimated action score table. Take its winner in that state's menu. In the comparison below the target f for that table is Q with the optimal continuation V(k). If a learning system instead targets the scores of a different controller, an extra comparison is needed to justify these hypotheses.
-/

def bpPlan (M : bpWorld S A) (w : Nat → S → A → Rat) :
    bpPolicy M where
  act k s := bpPick (w k s) (M.menu s)
  ok _ _ := bpMember _ _

/-!
**Theorem 13.3 · A budget for acting on estimates.** Suppose the scores w(k,s) have allowances x(k), y(k) against Q with continuation V(k) for every available action. At horizon n the optimal return exceeds the return of this estimated policy by at most S(x,n)+S(y,n) in every state.

**Proof.** At zero steps the two returns are the same. Assume the return bound for n steps at all successors. At index n, Lemma 13.1 compares the optimal value with the true score of the selected action with allowance x(n)+y(n). This score still contains the optimal continuation. Apply Lemma 4.3 and the induction hypothesis to replace it by the actual continuation of the estimated policy. Combining the allowances gives the two updated budgets.
-/

theorem bpPlanBound (M : bpWorld S A) (g : S → Rat)
    (w : Nat → S → A → Rat) (x y : Nat → Rat)
    (h : ∀ k s a, bpHas a (M.menu s) →
      bpQ M (bpV M g k) s a ≤ w k s a+x k ∧
      w k s a ≤ bpQ M (bpV M g k) s a+y k)
    (n : Nat) : ∀ s,
    bpV M g n s ≤ bpRun M (bpPlan M w) g n s +
      (bpBudget x n + bpBudget y n) := by
  induction n with
  | zero =>
    intro s
    simp only [bpV, bpRun, bpBudget]
    grind
  | succ n u =>
    intro s
    let a := (bpPlan M w).act n s
    have b : bpV M g (n+1) s ≤
        bpQ M (bpV M g n) s a+x n+y n :=
      bpNoisy _ _ _ _ _ (h n s)
    have c := bpQBound M _ _
      (bpBudget x n+bpBudget y n) u s a
    change _ ≤ bpQ M (bpRun M (bpPlan M w) g n) s a +
      (bpBudget x (n+1)+bpBudget y (n+1))
    simp only [bpBudget]
    grind

/-!
The two charges in the local comparison have quite different interpretations. Could a symmetric guarantee with x = y = e be improved from 2e to e just because the procedure commits to one action? A two-tip tournament at a tie gives a precise test.

**Exercise 13.4 · Simultaneous extremes.** For every rational e ≥ 0 find scores on two actions with both estimation errors bounded by e for which the true optimum minus the true score of the estimated winner is exactly 2e.

**Solution.** Place the action of true value −e on the left and the action of true value e on the right. Estimate both scores by zero. The estimated tie selects the left action while the best true value is e. The difference is 2e, including when both true values coincide at zero.
-/

theorem bpTwice (e : Rat) (h : 0 ≤ e) :
    let m := bpMenu.pair (.tip false) (.tip true)
    ∃ f w : Bool → Rat,
      (∀ a, f a ≤ w a+e ∧ w a ≤ f a+e) ∧
      bpTop m f - f (bpPick w m) = 2*e := by
  intro m
  let f := fun a : Bool => if a then e else -e
  let w := fun _ : Bool => (0 : Rat)
  refine ⟨f,w,?_,?_⟩
  · intro a
    cases a <;> simp only [f,w,Bool.false_eq_true,
      ↓reduceIte] <;> grind
  · have p := bpMax m f true (Or.inr rfl)
    have b : bpTop m f ≤ e := by
      apply (bpCeiling _ _ _).mpr
      intro a _
      cases a <;> simp only [f,Bool.false_eq_true,
        ↓reduceIte] <;> grind
    have t : bpPick w m = false := bpTie _ _ _ rfl
    change e ≤ bpTop m f at p
    rw [t]
    change bpTop m f - (-e) = _
    grind

/-!
# 14. Moving between two models

Suppose a simulator recommends a policy. To deploy that policy we care about its performance in the plant, relative to the best policy in the plant. A comparison of the two reported optimal values addresses only part of this question. Even if the optima have the same value, the models might disagree on which action attains it. We must also follow the particular simulated winner across the change of model.

Our comparison uses two worlds M and N on the same state and action types. Both have a zero terminal bill. Assume the mean immediate reward at each available pair lies in the interval from zero to one. Individual payments may extend outside the interval. We first establish a range for the possible continuation values.

## A bound on a policy in a single world

Let L(k) denote k in units of rational reward. Thus L(0) = 0 and L(k+1) = L(k)+1. Denote the zero bill by Z. We use Q(Z) to measure mean immediate reward because setting every continuation entry to zero leaves just the reward.
-/

def bpZ {S : Type} : S → Rat := fun _ => 0

def bpLength : Nat → Rat
  | 0 => 0
  | n+1 => bpLength n + 1

def bpUnit (M : bpWorld S A) :=
  ∀ s a, bpHas a (M.menu s) →
    0 ≤ bpQ M bpZ s a ∧ bpQ M bpZ s a ≤ 1

def bpRange (k : Nat) (v : S → Rat) :=
  ∀ s, 0 ≤ v s ∧ v s ≤ bpLength k

/-!
**Lemma 14.1 · The range of a return.** Under the mean reward assumption, the zero-bill return of any deterministic policy with k steps lies between 0 and L(k) at every state.

**Proof.** The zero bill is in the required range. At the next step the policy takes an available action. The previous return dominates the zero continuation by induction, so the new score dominates the mean immediate reward. In the other direction that same continuation is at most zero plus L(k). Apply Lemma 4.3 to bound the new score by the mean immediate reward plus L(k), at most L(k+1).
-/

theorem bpRunRange (M : bpWorld S A) (b : bpUnit M)
    (π : bpPolicy M) (k : Nat) :
    bpRange k (bpRun M π bpZ k) := by
  induction k with
  | zero =>
    intro s
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ k u =>
    intro s
    have a := b s _ (π.ok k s)
    have p := bpQMono M bpZ (bpRun M π bpZ k)
      (fun t => (u t).1) s (π.act k s)
    have q := bpQBound M (bpRun M π bpZ k) bpZ
      (bpLength k) (fun t => by
        have := (u t).2
        change bpRun M π bpZ k t ≤ 0+bpLength k
        grind) s (π.act k s)
    change 0 ≤ bpQ M (bpRun M π bpZ k) s (π.act k s) ∧
      bpQ M (bpRun M π bpZ k) s (π.act k s) ≤
        bpLength k + 1
    grind

/-!
## A simulation condition for continued decisions

Consider a proposed sequence of allowances e(k) with e(0) nonnegative. Write M related to N under e when the following one-step test holds. Take any two continuation functions u,v in the range from 0 to L(k) with u ≤ v+e(k) everywhere. For every action a available at s in M, require that a be available there in N and that Q in M with u be at most Q in N with v plus e(k+1). The test ranges over all such continuations. Chapter 15 supplies a way to discharge it from local data on draws.

The quantifier over continuations allows us to use the same test for two different policies or two optimizers. For policies, we ask them to give identical instructions. This is an equality of action functions. Their proofs of membership may concern different menus.
-/

def bpRelated (M N : bpWorld S A) (e : Nat → Rat) :=
  0 ≤ e 0 ∧
    ∀ k (u v : S → Rat), bpRange k u → bpRange k v →
      (∀ t, u t ≤ v t+e k) → ∀ s a,
        bpHas a (M.menu s) → bpHas a (N.menu s) ∧
          bpQ M u s a ≤ bpQ N v s a + e (k+1)

/-!
**Exercise 14.2 · Replay the same policy.** Assume both mean reward bounds and the relation from M to N under e. For policies with identical instructions show that the return in M is at most the return in N plus e(n) at every horizon n and state.

**Solution.** At zero steps both bills are zero and the initial allowance is nonnegative. For the induction step use Lemma 14.1 on each continuation and invoke the one-step relation with the induction comparison. The action in M is available by the policy record and equals the chosen action in N. The two scores in the comparison are therefore the next policy returns.
-/

theorem bpReplay (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e : Nat → Rat)
    (d : bpRelated M N e) (π : bpPolicy M)
    (ρ : bpPolicy N) (h : π.act = ρ.act) (n : Nat) :
    ∀ s, bpRun M π bpZ n s ≤ bpRun N ρ bpZ n s + e n := by
  induction n with
  | zero =>
    intro s
    have := d.1
    change (0 : Rat) ≤ 0 + e 0
    grind
  | succ n u =>
    intro s
    have p := (d.2 n _ _ (bpRunRange M b π n)
      (bpRunRange N c ρ n) u s _ (π.ok n s)).2
    rw [h] at p
    change bpQ M (bpRun M π bpZ n) s (π.act n s) ≤ _
    rw [h]
    exact p

/-!
**Proposition 14.3 · Compare the optimal values.** Under the same model assumptions, the optimal return in M is at most the optimal return in N plus e(n) at every horizon and state.

**Proof.** The optimal tables lie in the required ranges because they are returns of the greedy policies. The initial comparison follows from the equal bills. Apply the relation at the two optimal continuations using the induction hypothesis. The comparison holds action by action with the required membership transfer, so Theorem 11.1 bounds the two maxima.
-/

theorem bpModel (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e : Nat → Rat)
    (d : bpRelated M N e) (n : Nat) :
    ∀ s, bpV M bpZ n s ≤ bpV N bpZ n s + e n := by
  have r (W : bpWorld S A) (w : bpUnit W) (k : Nat) :
      bpRange k (bpV W bpZ k) := by
    rw [← (bpOptimal W bpZ).1 k]
    exact bpRunRange W w _ _
  induction n with
  | zero =>
    intro s
    have := d.1
    change (0 : Rat) ≤ 0 + e 0
    grind
  | succ n u =>
    intro s
    exact bpMenuBound _ _ _ _ _
      (d.2 n _ _ (r M b n) (r N c n) u s)

/-!
## Returning to the plant

Treat M as the plant and N as the simulator. The comparison of optima goes from M to N. The comparison of the chosen policy must go the other way, from N to M. This is why a model estimate designed for planning can require two directional tests. The two allowances can differ.

**Exercise 14.4 · The cost of deployment.** Let M relate to N under e and N to M under f, with both mean reward bounds. Suppose the policy π in M has the instructions of the greedy policy in N for bill zero. Prove that at horizon n the optimum in M exceeds the return of π by at most e(n)+f(n) in any state.

**Solution.** Bound the optimum in M by the optimum in N plus e(n). In N this optimum is attained by its greedy controller. Replay that policy back in M using the reverse relation and the equality of instructions. Add the second charge f(n).
-/

theorem bpDeploy (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e f : Nat → Rat)
    (d : bpRelated M N e) (r : bpRelated N M f)
    (π : bpPolicy M) (h : π.act = (bpGreedy N bpZ).act)
    (n : Nat) (s : S) :
    bpV M bpZ n s - bpRun M π bpZ n s ≤ e n + f n := by
  have a := bpModel M N b c e d n s
  have q := bpReplay N M c b f r _ π h.symm n s
  rw [(bpOptimal N bpZ).1] at q
  grind

/-!
# 15. The price of an incorrect transition

The simulator and the plant agree on mean immediate rewards. Each offers the same menu. There is a probability p at each decision of using a part of the transition law on which their next states may differ. A tempting error estimate charges for every possible mismatch separately, even after the two trajectories have already parted company. Can we give a sharp bound that keeps the common part of the draw in the calculation?

**Figure 15 · A shared branch.** The two models share a reward and successor lottery on one branch. On the exceptional branch the successor states can differ.

## A shared component of the transition

Specify the comparison by a literal decomposition of the lotteries. For each available state and action, both trees have a fork of left weight p. Their right subtrees are identical. The two left subtrees may differ but give the same mean immediate reward. This is a condition on presented trees. Equal laws might be written as different trees. Using this certificate in such a case would require supplying a common representation and justifying the change.

If the continuations in the two models differ by at most c in the direction of interest, the shared component can cost c. On the exceptional component compare the two continuations using only the remaining range from zero to L(k). The allowance for the whole step becomes p L(k)+(1−p)c. This formula suggests a new sequence H with initial value zero and next value given by this expression at c = H(k).
-/

def bpReadout (v : S → Rat) (z : Rat × S) :=
  z.1 + v z.2

def bpShare (M N : bpWorld S A) (p : Rat)
    (l : 0 ≤ p) (h : p ≤ 1) :=
  M.menu = N.menu ∧ ∀ s a, bpHas a (M.menu s) →
    ∃ x y d : bpLaw (Rat × S),
      M.draw s a = .fork p l h x d ∧
      N.draw s a = .fork p l h y d ∧
      bpMean (bpReadout bpZ) x = bpMean (bpReadout bpZ) y

def bpRisk (p : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => p * bpLength k + (1-p) * bpRisk p k

/-!
**Lemma 15.1 · One shared step.** Let u and v take values from zero to L(k), with u ≤ v+c everywhere. Under the shared component assumption and for any available action, Q in M at u is at most Q in N at v plus p L(k)+(1−p)c.

**Proof.** In the left subtree of M the mean of reward plus u is at most its mean immediate reward plus L(k). In the left subtree of N the mean of reward plus v is at least the same mean immediate reward. Thus the left difference is at most L(k). On the common right subtree use the directional allowance c with rewards canceled on each pair. Multiply by the respective nonnegative weights and add.
-/

theorem bpSharedStep (M N : bpWorld S A) (p : Rat)
    (l : 0 ≤ p) (h : p ≤ 1) (d : bpShare M N p l h)
    (k : Nat) (u v : S → Rat) (c : Rat)
    (a : bpRange k u) (b : bpRange k v)
    (e : ∀ t, u t ≤ v t+c)
    (s : S) (i : A) (ok : bpHas i (M.menu s)) :
    bpQ M u s i ≤ bpQ N v s i +
      (p * bpLength k + (1-p)*c) := by
  obtain ⟨x,y,z,m,n,same⟩ := d.2 s i ok
  have f := bpUniform x (bpReadout u) (bpReadout bpZ)
    (bpLength k) (fun w => by
      have := (a w.2).2
      unfold bpReadout bpZ
      grind)
  have g := bpUniform y (bpReadout bpZ) (bpReadout v)
    0 (fun w => by
      have := (b w.2).1
      unfold bpReadout bpZ
      grind)
  have q := bpUniform z (bpReadout u) (bpReadout v)
    c (fun w => by
      have := e w.2
      unfold bpReadout
      grind)
  have r : bpMean (bpReadout u) x ≤
      bpMean (bpReadout v) y + bpLength k := by grind
  have t := Rat.mul_le_mul_of_nonneg_left r l
  have j := Rat.mul_le_mul_of_nonneg_left q
    (show 0 ≤ 1-p by grind)
  change bpMean (bpReadout u) (M.draw s i) ≤
    bpMean (bpReadout v) (N.draw s i) + _
  rw [m,n,bpMean,bpMean]
  grind

/-!
**Exercise 15.2 · A bound with no unknown continuation.** Assume both mean reward bounds and the shared component condition. Show M relates to N under H and that the optimal zero-bill return in M is at most the corresponding optimum in N plus H(n) for every state and horizon.

**Solution.** The initial allowance is zero. At any step the menu equality transfers membership. Apply Lemma 15.1 with c = H(k). Its new allowance is H(k+1) by definition. This proves the relation required in Chapter 14, so Proposition 14.3 gives the value bound.
-/

theorem bpSimulation (M N : bpWorld S A) (p : Rat)
    (l : 0 ≤ p) (h : p ≤ 1) (d : bpShare M N p l h)
    (a : bpUnit M) (b : bpUnit N) :
    bpRelated M N (bpRisk p) ∧
    ∀ n s, bpV M bpZ n s ≤
      bpV N bpZ n s + bpRisk p n := by
  have r : bpRelated M N (bpRisk p) := by
    refine ⟨Rat.le_refl, ?_⟩
    intro k u v f g e s i ok
    refine ⟨?_, bpSharedStep M N p l h d k u v
      (bpRisk p k) f g e s i ok⟩
    rw [← d.1]
    exact ok
  exact ⟨r, bpModel M N a b _ r⟩

/-!
## A pair of plants attaining every allowance

Imagine an idle plant and an active one. The active plant pays one unit and remains active. An idle plant pays zero. Under the first model it starts operating for the next shift with probability p and otherwise stays idle. Under the second it always stays idle. Use two states true for active and false for idle and a single available action. We write the second model with a redundant fork so the shared branch is explicit.
-/

def bpJump (p : Rat) (l : 0 ≤ p) (h : p ≤ 1)
    (start : Bool) : bpWorld Bool Unit where
  menu _ := .tip ()
  draw s _ :=
    let r : Rat := if s then 1 else 0
    .fork p l h (.leaf (r,s || start)) (.leaf (r,s))

/-!
**Proposition 15.3 · Check the witness.** For any rational p in the unit interval, the start-enabled and start-disabled models both satisfy the mean reward bounds and have the required shared component.

**Proof.** In either model the two branches pay the same amount, one in the active state and zero in the idle state. Their weighted mean is that amount. The menus are identical. At each state take the right leaf as the common subtree. The left leaves pay the same immediate amount even though they can have different successors.
-/

theorem bpWitness (p : Rat) (l : 0 ≤ p) (h : p ≤ 1) :
    let J := bpJump p l h
    bpUnit (J true) ∧ bpUnit (J false) ∧
      bpShare (J true) (J false) p l h := by
  intro J
  have u (a : Bool) : bpUnit (J a) := by
    intro s i _
    cases s <;> simp only [J, bpQ, bpJump, bpZ, bpMean,
      Bool.false_eq_true, ↓reduceIte] <;> grind
  refine ⟨u true, u false, rfl, ?_⟩
  intro s i _
  let r : Rat := if s then 1 else 0
  exact ⟨.leaf (r,s || true), .leaf (r,s || false),
    .leaf (r,s), rfl, rfl, rfl⟩

/-!
The value comparison in Exercise 15.2 used arbitrary maximizing actions. Here there is only one action. If we attain the whole error even in this restricted case, no smaller uniform allowance for optimum values could follow from the assumptions alone. This is a statement about value prediction. With no competing action this particular example has no policy selection loss.

**Exercise 15.4 · Exact sharpness at every horizon.** In the pair just constructed, prove that the optimal return from idle in the start-enabled model minus the corresponding return in the start-disabled model equals H(n) for every n.

**Solution.** Induct jointly on three values. In the enabled model the active value equals L(n) and the idle value equals H(n). In the disabled model the idle value is zero. All three start at zero. From active, both branches give 1+L(n). From idle in the enabled model the branches give L(n) and H(n) with no immediate reward. Their mean is H(n+1). From idle in the disabled model both contributions remain zero. Subtract the two idle values.
-/

theorem bpSharp (p : Rat) (l : 0 ≤ p) (h : p ≤ 1)
    (n : Nat) :
    bpV (bpJump p l h true) bpZ n false -
      bpV (bpJump p l h false) bpZ n false = bpRisk p n := by
  let V := fun a => bpV (bpJump p l h a) bpZ
  have step (a s : Bool) (k : Nat) :
      let r : Rat := if s then 1 else 0
      V a (k+1) s = p * (r + V a k (s || a)) +
        (1-p) * (r + V a k s) := rfl
  have t : V true n true = bpLength n ∧
      V true n false = bpRisk p n ∧ V false n false = 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ n u =>
      have a := step true true n
      have b := step true false n
      have c := step false false n
      simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, Bool.true_or] at a b c
      rw [bpLength, bpRisk]
      grind
  change V true n false - V false n false = _
  grind

end

/-!
# 16. Discounting a transition

The robot receives a new request whenever it finishes a delivery. There is no last delivery with a specified terminal payment. What should it mean to quote the value of a dispatch rule today? We will treat the quote as a table of numbers accompanied by equations a reviewer can check. A new number d, the discount, converts one unit of value immediately after a transition into d units today. Throughout the control problem 0 ≤ d < 1.

Before writing an equation for a value we have to say how a transition reads a table. A random destination is a rule for taking an average of the entries. The operator viewpoint proves useful when a large simulator is accessible through only a few of its operations. It also isolates a subtle requirement. An average must respect the ordering of two entire tables, even when the tables contain both credits and penalties.

## What the verifier receives

Let S be the type of states. A table f assigns a rational number to each state. A reader L maps a whole table to one rational number. A law is a reader which returns constants unchanged, commutes with addition and rational scaling, and preserves pointwise order. For a finite state space these tests have the familiar meaning of normalized nonnegative weights. We will use the tests directly. This allows the proof of an inequality to cite just the operation it needs.
-/

abbrev DpTable (S : Type) := S → Rat
abbrev DpRead (S : Type) := DpTable S → Rat

structure DpLaw {S : Type} (L : DpRead S) : Prop where
  unit : ∀ c, L (fun _ => c) = c
  add : ∀ f g, L (fun s => f s + g s) = L f + L g
  mul : ∀ c f, L (fun s => c * f s) = c * L f
  mono : ∀ f g, (∀ s, f s ≤ g s) → L f ≤ L g

section

variable {S A : Type}

def dpPoint (u : S) : DpRead S := fun f => f u

/-!
## Starting with two destinations

A deterministic trip has a single destination. Such trips are enough to anchor a construction in which a sequence of binary choices determines the final destination. Even a deterministic trip can have a random continuation, which is why the input to a reader is a table of future values.

**Exercise 16.1 · A known destination.** Show that reading the entry at u is a law.

**Solution.** A constant table reads its constant at u. A sum or multiple reads the sum or multiple of the corresponding entries at u. Specializing the pointwise inequality to u proves order preservation.
-/

theorem dpPointLaw (u : S) : DpLaw (dpPoint u) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ h => h u⟩

def dpBlend (t : Rat) (L R : DpRead S) : DpRead S :=
  fun f => (1 - t) * L f + t * R f

/-!
A trip to the right destination has probability t. Either destination can itself be replaced by an entire law. In that case t describes the first choice, before the second source of uncertainty has been resolved.

**Proposition 16.2 · A binary mixture.** Let L and R be laws and let 0 ≤ t ≤ 1. The reader (1 − t)L + tR is a law.

**Proof.** The coefficients sum to one, so the mixture fixes a constant. Distribute over the two component identities for addition and scaling. To compare two inputs, use order preservation in each component, multiply the two inequalities by their respective nonnegative weights and add.
-/

theorem dpBlendLaw {L R : DpRead S} (l : DpLaw L)
    (r : DpLaw R) {t : Rat} (a : 0 ≤ t) (b : t ≤ 1) :
    DpLaw (dpBlend t L R) := by
  constructor <;> unfold dpBlend
  · intro c
    rw [l.unit, r.unit]
    grind only
  · intro f g
    rw [l.add, r.add]
    grind only
  · intro c f
    rw [l.mul, r.mul]
    grind only
  · intro f g h
    have x := Rat.mul_le_mul_of_nonneg_left
      (l.mono f g h) (show 0 ≤ 1 - t by grind)
    have y := Rat.mul_le_mul_of_nonneg_left
      (r.mono f g h) a
    grind only

/-!
## Two ways to carry a discrepancy

When both tables are known, an analyst might evaluate their difference directly. In a large problem the analyst may have only a bound on the difference. It is worth distinguishing these two cases now. A later comparison between two policies must sometimes be made without knowing either value.

**Exercise 16.3 · Signed differences.** Prove that a law applied to f − g gives Lf − Lg.

**Solution.** Express the input as f plus the multiple −1 times g. Apply the two linearity identities and simplify the resulting scalar expression.
-/

theorem dpDiff {L : DpRead S} (l : DpLaw L)
    (f g : DpTable S) :
    L (fun s => f s - g s) = L f - L g := by
  have k := l.add f (fun s => -1 * g s)
  rw [l.mul] at k
  have h (x : Rat) : -1 * x = -x := by grind only
  simpa only [h, Rat.sub_eq_add_neg] using k

/-!
**Lemma 16.4 · Passing a ceiling through a law.** If f(s) ≤ g(s) + b at every state, then Lf ≤ Lg + b for any law L and any rational b.

**Proof.** Compare f with the table obtained by adding the constant b to g. Read that sum using additivity. The reader returns exactly b for the second summand.
-/

theorem dpShift {L : DpRead S} (l : DpLaw L)
    {f g : DpTable S} {b : Rat}
    (h : ∀ s, f s ≤ g s + b) : L f ≤ L g + b := by
  have k := l.mono f (fun s => g s + b) h
  rw [l.add g (fun _ => b), l.unit] at k
  exact k


/-!
## Recovering the probabilities from a reader

Suppose the transition law is hidden inside a program. We may submit any rational table and ask for its reading. Is there a probability vector that would give exactly the same answers? Assume we have a list J containing every state exactly once. A reader obeys the four rules of a law if and only if there are nonnegative rational weights w(i) with sum one over J such that every table f has reading

L(f) = ∑ over i in J of w(i)f(i).

To recover the weights, submit the table that pays one at i and zero everywhere else. Call this table hᵢ and set w(i) = L(hᵢ). The zero table lies below hᵢ, so monotonicity and the constant rule give w(i) ≥ 0.

Now hide the entries of f outside a sublist by setting them to zero. An empty list leaves the zero table, whose reading is zero. When a new state i is added to the list, the table gains exactly f(i)hᵢ. The absence of repetitions matters here. A second copy of i would charge for an entry already restored. By additivity and scaling the reading changes by the signed amount f(i)w(i). Induction gives the weighted sum on the sublist. On the entire list no entry is hidden. This proves the formula. Applying it to the table of ones shows that the recovered weights sum to one.

Conversely, form the indicated sum with any such weights. A constant comes out unchanged because the weights sum to one. Distributing over addition and pulling out a rational multiplier give both linearity rules. Finally, multiplying each pointwise comparison by its nonnegative weight and adding proves order preservation.

# 17. The largest discrepancy

Suppose two engineers submit incompatible value tables. At each state the first engineer can justify the discrepancy by pointing to the discrepancies expected one trip later, discounted by d. Could both tables pass this test in both directions? Following the successive destinations one at a time can be frustrating. Some trips form cycles. A peak argument lets us examine the state where the defense is hardest to sustain.

## Attainment

Write Peak(S) for the assertion that every rational table on S attains a largest entry. The assertion includes nonemptiness. We first build it from a covering list. Keeping one incumbent outside the list avoids a special definition of the largest entry of an empty table. This matters when the list is exhausted in a recursive call.
-/

def DpPeak (S : Type) : Prop :=
  ∀ f : DpTable S, ∃ u, ∀ s, f s ≤ f u

/-!
**Lemma 17.1 · Search with an incumbent.** For any table f, incumbent x and list J of states, there is a state among x and J whose value dominates the values of x and every member of J.

**Proof.** The empty list leaves x as winner. With first entry y, use the winner on the tail with incumbent x. If y has at most the winning value, keep that winner. Otherwise y dominates the tail and x by transitivity, so replace the winner by y. Both choices belong to the enlarged collection.
-/

theorem dpSearch (f : DpTable S) (x : S) (J : List S) :
    ∃ z, (z = x ∨ z ∈ J) ∧ f x ≤ f z ∧
      ∀ y ∈ J, f y ≤ f z := by
  induction J with
  | nil => exact ⟨x, Or.inl rfl, Rat.le_refl, by simp⟩
  | cons y J ih =>
    obtain ⟨z, hz, a, b⟩ := ih
    rcases Rat.le_total (a := f y) (b := f z) with c | c
    · refine ⟨z, ?_, a, ?_⟩
      · simp only [List.mem_cons]
        grind only
      intro u hu
      rcases List.mem_cons.mp hu with rfl | k
      · exact c
      exact b u k
    refine ⟨y, Or.inr (by simp), Rat.le_trans a c, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | k
    · exact Rat.le_refl
    exact Rat.le_trans (b u k) c

/-!
**Exercise 17.2 · Certifying attainment.** Show that a state x and a list covering every state suffice for Peak(S), even if names are repeated.

**Solution.** Apply the search to the proposed table with incumbent x. For any state, use its membership in the list to invoke the last inequality in the search guarantee. No argument counts occurrences.
-/

theorem dpCover (x : S) (J : List S)
    (h : ∀ s, s ∈ J) : DpPeak S := by
  intro f
  obtain ⟨u, _, _, b⟩ := dpSearch f x J
  exact ⟨u, fun s => b s (h s)⟩

/-!
## How much error survives?

A deployed table is often rounded. Give the engineer an additional allowance e at each step. Ask for a total bound b that pays the allowance from the fraction of the budget lost to discounting. The test e ≤ (1 − d)b involves no division. It can also expose a systematic bias when e is negative.

**Exercise 17.3 · The price of one step.** Suppose d < 1, z ≤ dz + e and e ≤ (1 − d)b. Prove z ≤ b.

**Solution.** Move dz to the left, factor out 1 − d and compare with the allowance. Both sides have the same strictly positive factor, which can be canceled.
-/

theorem dpPrice {d z e b : Rat} (a : d < 1)
    (h : z ≤ d * z + e) (p : e ≤ (1 - d) * b) :
    z ≤ b := by
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-d by grind)
  grind only

/-!
The next statement allows a different destination law Lₛ at every state. A particular policy will later supply those laws. The two tables in the comparison must use the same law at the state being tested. This is the place where choosing a common action in two decision problems will matter.

**Theorem 17.4 · Discounted maximum principle.** Assume Peak(S), laws Lₛ and 0 ≤ d < 1. Suppose x(s) − y(s) ≤ d times the difference Lₛx − Lₛy, plus e, at every s. If e ≤ (1 − d)b, then x(s) ≤ y(s) + b everywhere.

**Proof.** Take a state u maximizing x − y, with peak z. Then x ≤ y + z everywhere. Lemma 16.4 gives Lᵤx − Lᵤy ≤ z. Multiply by the nonnegative d and use the given inequality at u. Now z ≤ dz + e, so Exercise 17.3 gives z ≤ b. Every discrepancy is bounded by this same peak.
-/

theorem dpMaximum (peak : DpPeak S) (L : S → DpRead S)
    (l : ∀ s, DpLaw (L s)) {d e b : Rat}
    (a : 0 ≤ d) (c : d < 1) {x y : DpTable S}
    (h : ∀ s, x s - y s ≤ d * (L s x - L s y) + e)
    (p : e ≤ (1 - d)*b) (s : S) : x s ≤ y s + b := by
  obtain ⟨u, hu⟩ := peak (fun i => x i - y i)
  let z := x u - y u
  have k : L u x ≤ L u y + z := by
    apply dpShift (l u)
    intro i
    have m : x i - y i ≤ z := hu i
    grind only
  have n := Rat.mul_le_mul_of_nonneg_left
    (show L u x - L u y ≤ z by grind) a
  have m : z ≤ d*z + e := by
    have j := h u
    unfold z at *
    grind only
  have r := dpPrice c m p
  have t : x s - y s ≤ z := hu s
  grind only


/-!
# 18. A value as an equation

At a depot a dispatch decision earns a reward immediately and determines a law for the next depot. We could simulate until the remaining payments appear negligible. That method raises separate questions about truncation and sampling error. There is another option when the transition data are known. Ask for a table which agrees with the result of one more decision followed by the very same table.

**Figure 18 · Testing a quoted value.** One policy fixes the action. The next-state reading is discounted and added to the immediate reward.

## The model

A discounted decision problem M has states S, actions A, discount d, reward r(s,a) and destination laws P(s,a). The action set is common to all states. For a continuation x let Q(x,s,a) be r(s,a) + d P(s,a)x. A stationary deterministic policy p picks one action p(s) per state. Its Bellman update at s is Q(x,s,p(s)).

Call a table x an evaluation of p if its Bellman update equals x at every state. Our theorems compare supplied evaluations. We will make existence a separate hypothesis whenever a procedure calls for a solution of these equations and will construct the needed solutions explicitly in the deployment example. The development needs no assumption about convergence of a simulator.
-/

structure DpModel (S A : Type) where
  d : Rat
  low : 0 ≤ d
  high : d < 1
  r : S → A → Rat
  P : S → A → DpRead S
  law : ∀ s a, DpLaw (P s a)

variable {M : DpModel S A} {p q : S → A}
variable {x y v w u : DpTable S}

def dpQ (M : DpModel S A) (v : DpTable S) (s : S)
    (a : A) := M.r s a + M.d * M.P s a v

def DpEval (M : DpModel S A) (p : S → A)
    (v : DpTable S) : Prop :=
  ∀ s, dpQ M v s (p s) = v s

/-!
## The reward cancels

When one compares two possible continuations behind a fixed decision, the current reward ought to disappear. This cancellation gives a useful way to test implementations. A difference of two large numbers can be small, and every identity here holds in exact rational arithmetic.

**Exercise 18.1 · Keeping the same decision.** Show that Q(x,s,a) − Q(y,s,a) equals d times the difference P(s,a)x − P(s,a)y.

**Solution.** Expand both action scores. Cancel the common reward, then distribute d over the difference in the opposite direction.
-/

theorem dpCancel (M : DpModel S A) (x y : DpTable S)
    (s : S) (a : A) :
    dpQ M x s a - dpQ M y s a =
      M.d * (M.P s a x - M.P s a y) := by
  unfold dpQ
  grind only

/-!
**Exercise 18.2 · The direction of an update.** Given x ≤ y pointwise, prove Q(x,s,a) ≤ Q(y,s,a) for every state and action.

**Solution.** Read the tables with the same destination law. Its order property gives an inequality. Multiplication by d preserves it, and adding the immediate reward to both sides preserves it again.
-/

theorem dpMono (M : DpModel S A) (h : ∀ s, x s ≤ y s)
    (s : S) (a : A) : dpQ M x s a ≤ dpQ M y s a := by
  have j := (M.law s a).mono x y h
  exact Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left j M.low)

/-!
## Checking brackets

A proposed lower table x passes the check if a single update lifts it or leaves it in place. An upper table y must move in the reverse direction. Both checks are local. Each row uses the proposed table and the known transition data at that row.

**Theorem 18.3 · Comparison for a fixed policy.** Under Peak(S), if x(s) ≤ Q(x,s,p(s)) and Q(y,s,p(s)) ≤ y(s) at every state, then x ≤ y.

**Proof.** Subtract the two row bounds. The discrepancy x(s) − y(s) is at most the difference of the two scores, which reduces by Exercise 18.1 to the discounted difference of readings. Use the maximum principle with the destination law of p at each state, taking both the allowance and total budget to be zero.
-/

theorem dpCompare (peak : DpPeak S)
    (lo : ∀ s, x s ≤ dpQ M x s (p s))
    (hi : ∀ s, dpQ M y s (p s) ≤ y s)
    (s : S) : x s ≤ y s := by
  have h (i : S) : x i - y i ≤
      M.d * (M.P i (p i) x - M.P i (p i) y) + 0 := by
    rw [← dpCancel]
    have a := lo i
    have b := hi i
    grind only
  have t := dpMaximum peak (fun i => M.P i (p i))
    (fun i => M.law i (p i)) M.low M.high h
    (b := 0) (by grind only) s
  grind only

/-!
**Corollary 18.4 · Uniqueness.** Under Peak(S), two evaluations of the same policy are equal.

**Proof.** Each evaluation passes both row checks by equality. Put the first one below and the second above, then exchange their roles. Antisymmetry at each state identifies the tables.
-/

theorem dpUnique (peak : DpPeak S)
    (a : DpEval M p x) (b : DpEval M p y) : x = y := by
  funext s
  have k (v w : DpTable S) (e : DpEval M p v)
      (f : DpEval M p w) : v s ≤ w s := by
    apply dpCompare (M := M) (p := p) peak
    · intro i
      rw [e i]
      exact Rat.le_refl
    intro i
    rw [f i]
    exact Rat.le_refl
  exact Rat.le_antisymm (k x y a b) (k y x b a)


/-!
# 19. Which action should change?

A planner has evaluated the current policy p as v. At one busy depot, sending the robot east and then returning to p promises a higher value than sending it west. Does the comparison survive if the robot goes east on every return to this depot? The transition law changes when we change the decision. A trip could return much sooner than it did under p. We need an argument which incorporates the change in future behavior.

## Local gains

The advantage of an action relative to v is Q(v,s,a) − v(s). The advantage of following the current policy is zero when v is its evaluation. A candidate policy q is greedy for v when it maximizes Q(v,s,a) over a separately at every s. A candidate can have nonnegative advantage everywhere without being greedy. This weaker condition already answers the question about repeated visits.

In a numerical implementation a positive but tiny advantage is sensitive to rounding. For now all gains are exact. In particular a zero advantage is a true tie relative to the supplied value table.
-/

def dpAdv (M : DpModel S A) (v : DpTable S) (s : S)
    (a : A) := dpQ M v s a - v s

def DpGreedy (M : DpModel S A) (q : S → A)
    (v : DpTable S) : Prop :=
  ∀ s a, dpQ M v s a ≤ dpQ M v s (q s)

/-!
**Theorem 19.1 · Policy improvement.** Assume Peak(S). Let q have evaluation w. For any v, if q has nonnegative advantage relative to v at every state, then v(s) ≤ Q(v,s,q(s)) ≤ w(s) for every s.

**Proof.** The first inequality is the advantage test. It makes v a lower table for q, while w satisfies the upper test by equality. Comparison gives v ≤ w everywhere. Use order preservation of the update with the action q(s) to replace the continuation v by w. The resulting score equals w(s).
-/

theorem dpImprove (peak : DpPeak S) (b : DpEval M q w)
    (h : ∀ s, 0 ≤ dpAdv M v s (q s)) (s : S) :
    v s ≤ dpQ M v s (q s) ∧ dpQ M v s (q s) ≤ w s := by
  have lo (i : S) : v i ≤ dpQ M v i (q i) := by
    have k := h i
    unfold dpAdv at k
    grind only
  have hi (i : S) : dpQ M w i (q i) ≤ w i := by
    rw [b i]
    exact Rat.le_refl
  have r := dpMono M (dpCompare peak lo hi) s (q s)
  rw [b s] at r
  exact ⟨lo s, r⟩

/-!
The intermediate number in the theorem is useful. The policy evaluation w could be expensive to obtain. The gain computed from one decision is already a lower bound on the gain obtained after a permanent switch, provided the other decisions pass their tests.

**Exercise 19.2 · Strictness at a changed state.** Under the hypotheses of Theorem 19.1, suppose q has strictly positive advantage at u. Show v(u) < w(u).

**Solution.** The strict sign gives v(u) < Q(v,u,q(u)). The upper inequality in Theorem 19.1 then gives the strict comparison with w(u). No condition on how often u is visited from other states enters this conclusion.
-/

theorem dpStrict (peak : DpPeak S) (b : DpEval M q w)
    (h : ∀ s, 0 ≤ dpAdv M v s (q s)) (u : S)
    (a : 0 < dpAdv M v u (q u)) : v u < w u := by
  have k := (dpImprove peak b h u).2
  unfold dpAdv at a
  grind only

/-!
## From a collection of tests to a policy

The role of an action selector depends on the action space. In a finite nonempty menu we can reuse the peak property from Chapter 17. This proves existence of a policy even when different states prefer different members of a tie. The proof uses choice to package the winners. It does not prescribe a tie-breaking algorithm.

**Proposition 19.3 · Greedy selection.** If Peak(A) holds for the action type, each v admits a greedy policy.

**Proof.** At each state apply Peak(A) to the score as a function of the action. Choose a winning action for that state. Its winning inequality is exactly the required comparison with every competing action at that state.
-/

theorem dpSelect (M : DpModel S A) (v : DpTable S)
    (a : DpPeak A) : ∃ q, DpGreedy M q v := by
  let wins := fun s => a (dpQ M v s)
  exact ⟨fun s => Classical.choose (wins s),
    fun s => Classical.choose_spec (wins s)⟩

/-!
One practical rule is to retain the old action when it is among the winners. The mathematical justification for the next value comparison allows any winner. Later we will distinguish convergence of values from stabilization of the chosen actions.

**Exercise 19.4 · No hidden loss in a greedy step.** Let v evaluate p and let q be greedy for v. Show that the advantage of q is nonnegative everywhere, even when several actions tie for the largest score.

**Solution.** Test the greedy inequality against the action p(s). Its score equals v(s) by the evaluation equation. Subtract that value to get the sign of the advantage.
-/

theorem dpNonneg (a : DpEval M p v)
    (g : DpGreedy M q v) (s : S) :
    0 ≤ dpAdv M v s (q s) := by
  have h := g s (p s)
  rw [a s] at h
  unfold dpAdv
  grind only


/-!
# 20. A certificate for every policy

Imagine receiving a table v and a dispatch policy p with the claim that they are optimal from every starting depot. Enumerating policies costs a whole action choice per depot, so the number of competitors can be enormous. Yet the evidence for optimality can be short. The table must pass one equation per state and one upper test per state and action.

## Statewise optimality

We compare stationary deterministic policies with supplied evaluations for the same model. A table dominates the competitors if each such evaluation lies below it at every state. A certificate consists of an evaluation of the proposed policy and a proof that the policy is greedy for its own evaluation. This definition of dominance deliberately separates the issue of which policy equations can be solved. The reverse implication will ask for enough solvability to exclude a local violation.
-/

def DpTop (M : DpModel S A) (v : DpTable S) : Prop :=
  ∀ q w, DpEval M q w → ∀ s, w s ≤ v s

def DpCert (M : DpModel S A) (p : S → A)
    (v : DpTable S) : Prop :=
  DpEval M p v ∧ DpGreedy M p v

/-!
**Lemma 20.1 · All actions test below the table.** A certified policy and table satisfy Q(v,s,a) ≤ v(s) for every action a at every state s.

**Proof.** Greediness bounds the candidate score by the chosen score. The evaluation equation replaces the latter by the table entry.
-/

theorem dpCeiling (c : DpCert M p v) (s : S) (a : A) :
    dpQ M v s a ≤ v s := by
  have h := c.2 s a
  rw [c.1 s] at h
  exact h

/-!
**Theorem 20.2 · Verification.** Under Peak(S) a certified table dominates every evaluated competitor.

**Proof.** Fix a competitor q and its evaluation w. For policy q, the table w satisfies the lower test by equality. The table v satisfies the upper test by Lemma 20.1 applied to action q(s) at each s. Apply comparison for that single policy. Since q was arbitrary this covers the full competition.
-/

theorem dpOptimal (peak : DpPeak S) (c : DpCert M p v) :
    DpTop M v := by
  intro q w ev
  apply dpCompare (M := M) (p := q) peak
  · intro s
    rw [ev s]
    exact Rat.le_refl
  exact fun s => dpCeiling c s (q s)

/-!
## Testing necessity

Could an evaluation dominate the competitors and still fail one of the local upper tests? If a greedy replacement is available and can be evaluated, its one-step score is squeezed between the old and new tables. This gives a way to turn domination into a local inequality.

In applications it is convenient to specify an evaluation procedure for every policy. We will see precisely which call to such a procedure is used. An implementation can instead supply just the witness used by this proof.

**Exercise 20.3 · A converse with evaluation access.** Assume Peak(S), Peak(A) and existence of an evaluation for every policy. If v evaluates p and dominates every evaluated competitor, prove that p and v are certified.

**Solution.** Select q greedy for v and obtain its evaluation w. By Exercise 19.4 its advantages are nonnegative. The improvement theorem bounds Q(v,s,q(s)) by w(s), which dominance bounds by v(s). Every action scores at most the greedy score. Substituting Q(v,s,p(s)) for v(s) proves greediness of p.
-/

theorem dpConverse (peak : DpPeak S) (menu : DpPeak A)
    (solve : ∀ q, ∃ w, DpEval M q w) (e : DpEval M p v)
    (h : DpTop M v) : DpCert M p v := by
  obtain ⟨q, g⟩ := dpSelect M v menu
  obtain ⟨w, a⟩ := solve q
  refine ⟨e, ?_⟩
  intro s b
  have k := (dpImprove peak a (dpNonneg e g) s).2
  rw [e s]
  exact Rat.le_trans (g s b) (Rat.le_trans k (h q w a s))

/-!
## A different choice at a tie

The certificate identifies a table. It need not identify a unique action. For a policy q which chooses different actions at some states we can ask a more informative question than whether q equals p. Does every changed action exhaust the local ceiling? If so, checking optimality of q requires no new equation solve.

**Exercise 20.4 · The entire set of optimal evaluations.** Assume Peak(S). Let p and v be certified. For a policy q with evaluation w, prove that w equals v if and only if Q(v,s,q(s)) = v(s) at every state.

**Solution.** If w equals v, the required equations are the evaluation equations for q. In the reverse direction these equations exhibit v as a second evaluation of q. Uniqueness for that policy identifies w with v.
-/

theorem dpTies (peak : DpPeak S) (_c : DpCert M p v)
    (e : DpEval M q w) :
    w = v ↔ ∀ s, dpQ M v s (q s) = v s := by
  constructor
  · intro k
    rw [← k]
    exact e
  intro k
  exact dpUnique peak e k


/-!
# 21. Exact policy iteration

The verification principle suggests a search. Start with a dispatch policy, evaluate it, take a greedy policy for the resulting table and repeat. If the evaluation stays fixed in an update, every component needed for a certificate is already on the desk. How many updates could be needed if the action selector is free to move between ties?

**Figure 21 · A policy record.** Compare the new policy with the previous evaluation before solving its own equation. A repeat has consequences for the earlier entry.

## What an iteration record contains

Consider sequences pᵢ and vᵢ indexed from zero. Require vᵢ to evaluate pᵢ and p at the next index to be greedy for vᵢ. We reason about a record of legal steps. The termination bound will only use a finite prefix. Extending a stopped record by repeating the final certified policy is natural. No condition demands a change if an equally good action is available.
-/

def DpRun (M : DpModel S A) (p : Nat → S → A)
    (v : Nat → DpTable S) : Prop :=
  ∀ i, DpEval M (p i) (v i) ∧
    DpGreedy M (p (i+1)) (v i)

/-!
**Exercise 21.1 · No return to a smaller value.** Assume Peak(S) and a legal record. For i ≤ j prove vᵢ(s) ≤ vⱼ(s) at every state s.

**Solution.** For one step use nonnegativity of the greedy advantages and both sides of the improvement bound. For an arbitrary later index, induct on that index. An equal index requires only reflexivity. Otherwise compose the comparison up to its predecessor with the last step.
-/

theorem dpAscent {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v) (i j : Nat)
    (h : i ≤ j) (s : S) : v i s ≤ v j s := by
  induction j with
  | zero =>
    have a : i = 0 := by omega
    rw [a]
    exact Rat.le_refl
  | succ j ih =>
    by_cases a : i = j + 1
    · rw [a]
      exact Rat.le_refl
    have e := dpNonneg (r j).1 (r j).2
    have k := dpImprove peak (r (j+1)).1 e s
    exact Rat.le_trans (ih (by omega))
      (Rat.le_trans k.1 k.2)

/-!
**Theorem 21.2 · A repeated policy certifies the earlier visit.** Assume Peak(S) and a legal record. If pᵢ = pⱼ for i < j then pᵢ and vᵢ are certified.

**Proof.** Uniqueness gives vⱼ = vᵢ. The evaluation after step i lies below vⱼ by ascent. The greedy score at step i is at most that next evaluation by improvement. Consequently every action scores at most vᵢ, which the current policy attains. This proves the missing greedy condition.
-/

theorem dpAgain {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v) {i j : Nat}
    (h : i < j) (k : p i = p j) : DpCert M (p i) (v i) := by
  have e := (r j).1
  rw [← k] at e
  have a := dpUnique peak e (r i).1
  refine ⟨(r i).1, ?_⟩
  intro s b
  have g := (r i).2
  have t := dpNonneg (r i).1 g
  have m := (dpImprove peak (r (i+1)).1 t s).2
  have n := dpAscent peak r (i+1) j h s
  rw [a] at n
  rw [(r i).1 s]
  exact Rat.le_trans (g s b) (Rat.le_trans m n)

/-!
## Counting without computing all values

We need a counting fact about the domain of policies. Its proof reasons only about the names in a record and applies even if the list contains more than one copy of a name. We use equality of mathematical policies. When a system stores parameter vectors, two different vectors can encode exactly the same policy.

**Exercise 21.3 · One more entry than names.** Suppose a sequence has its entries from index 0 through n in a list of length n. Find indices i < j ≤ n with equal entries.

**Solution.** For n zero the first entry cannot belong to the empty list. For length n + 1, first look for a later copy of the initial entry among the remaining n + 1 positions. If none exists, erase one occurrence of that initial name from the list. All later entries still belong to the shortened list. Apply induction to the sequence starting one position later, and increase both resulting indices by one.
-/

theorem dpRepeat {B : Type} (n : Nat) (J : List B)
    (f : Nat → B) (k : J.length = n)
    (h : ∀ i, i ≤ n → f i ∈ J) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  classical
  induction n generalizing J f with
  | zero =>
    have q := h 0 (by omega)
    simp [List.eq_nil_of_length_eq_zero k] at q
  | succ n ih =>
    by_cases a : ∃ j, j ≤ n ∧ f (j+1) = f 0
    · obtain ⟨j, hj, b⟩ := a
      exact ⟨0, j+1, by omega, by omega, b.symm⟩
    have e : (J.erase (f 0)).length = n := by
      rw [List.length_erase_of_mem (h 0 (by omega)), k]
      omega
    have g (j : Nat) (b : j ≤ n) :
        f (j+1) ∈ J.erase (f 0) := by
      have z : f (j+1) ≠ f 0 := fun y => a ⟨j, b, y⟩
      exact (List.mem_erase_of_ne z).mpr (h _ (by omega))
    obtain ⟨i, j, c, d, l⟩ :=
      ih _ (fun j => f (j+1)) e g
    exact ⟨i+1, j+1, by omega, by omega, l⟩

/-!
**Theorem 21.4 · Finite search bound.** Under Peak(S) let a list J cover all policies in a legal record. At some index i strictly less than the length of J, the policy and its evaluation are certified.

**Proof.** Take as many updates as there are entries of J. Counting the initial policy as well produces a repetition by Exercise 21.3. Theorem 21.2 certifies the earlier visit. Its index is strictly below the number of updates. This bounds the first certificate even if a policy selector subsequently cycles among ties.
-/

theorem dpStop {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v)
    (J : List (S → A)) (h : ∀ i, p i ∈ J) :
    ∃ i, i < J.length ∧ DpCert M (p i) (v i) := by
  obtain ⟨i, j, a, b, c⟩ :=
    dpRepeat J.length J p rfl (fun i _ => h i)
  exact ⟨i, by omega, dpAgain peak r a c⟩


/-!
# 22. A residual and its price

The evaluator now returns a table x with visible errors in its equations. A single residual of a tenth of a unit may sound small. With discount 99/100, the corresponding allowance in total value can be ten units. An operator deciding whether to deploy a policy needs to know whether this amplification reflects a genuine risk.

## One action for the comparison

Write the residual of x for a policy p as Q(x,s,p(s)) − x(s). A positive residual means that a single update raises the table. To bound x above by y plus a budget, we need control of how far x lies above its update, together with how far the update of y lies above y. Their sum is the residual of y minus the residual of x.

An important advantage of this comparison is that two inaccurate tables can have almost identical residuals. Using the difference directly preserves cancellation. Charging the magnitude of each error separately would discard it.
-/

def dpRes (M : DpModel S A) (p : S → A)
    (x : DpTable S) : DpTable S :=
  fun s => dpAdv M x s (p s)

/-!
**Lemma 22.1 · An ordered residual budget.** Assume Peak(S). If the residual of y minus the residual of x for p is at most e everywhere and e ≤ (1 − d)b, then x ≤ y + b pointwise.

**Proof.** Expand the difference of residuals and move the scores to the right. The discrepancy x − y is bounded by the difference of scores plus e. Cancel the reward in the scores. This is the exact hypothesis of the discounted maximum principle for the transition laws selected by p.
-/

theorem dpBudget (peak : DpPeak S) {e b : Rat}
    (h : ∀ s, dpRes M p y s - dpRes M p x s ≤ e)
    (k : e ≤ (1 - M.d)*b) : ∀ s, x s ≤ y s + b := by
  apply dpMaximum peak (fun s => M.P s (p s))
    (fun s => M.law s (p s)) M.low M.high _ k
  intro s
  have m := h s
  unfold dpRes dpAdv at m
  rw [← dpCancel]
  grind only

/-!
**Exercise 22.2 · A lower check for a chosen policy.** Assume Peak(S) and let w evaluate q. If the residual of x for q is at least −e everywhere and e ≤ (1 − d)b, prove x ≤ w + b pointwise.

**Solution.** The residual of w for q vanishes. Subtracting the residual of x therefore gives a difference at most e. Apply Lemma 22.1 with y equal to w. This uses only one side of the residual test.
-/

theorem dpLower (peak : DpPeak S) (ev : DpEval M q w)
    {e b : Rat} (h : ∀ s, -e ≤ dpRes M q x s)
    (k : e ≤ (1 - M.d)*b) : ∀ s, x s ≤ w s + b := by
  apply dpBudget (p := q) peak _ k
  intro s
  have t := h s
  unfold dpRes dpAdv at *
  rw [ev s]
  grind only

/-!
## Two tests on one report

A quality report should include a lower test for the proposed dispatch rule and a separate ceiling on every action at the submitted table. The second test protects against an overlooked alternative. Denote the two per-step allowances by e and f. We keep two budgets, so the reader can see the part of the uncertainty that further evaluation of q could remove.

**Theorem 22.3 · Loss against any evaluated policy.** Assume Peak(S). Let w evaluate q, and let v evaluate any competitor p. Suppose every action has advantage at most f relative to x, and q has advantage at least −e everywhere relative to x. If e ≤ (1 − d)b and f ≤ (1 − d)c then v ≤ w + b + c pointwise.

**Proof.** The residual of v for p vanishes. The residual of x for p is bounded by f, so the ordered comparison gives v ≤ x + c. The lower check for q gives x ≤ w + b. Adding c to that bound proves the claim. The comparison needs no assumption that either policy is optimal.
-/

theorem dpReport (peak : DpPeak S) (a : DpEval M p v)
    (m : DpEval M q w) {e f b c : Rat}
    (hi : ∀ s j, dpAdv M x s j ≤ f)
    (lo : ∀ s, -e ≤ dpRes M q x s)
    (k : e ≤ (1-M.d)*b) (l : f ≤ (1-M.d)*c)
    (s : S) : v s ≤ w s + b + c := by
  have j (i : S) : dpRes M p x i - dpRes M p v i ≤ f := by
    have t := hi i (p i)
    unfold dpRes dpAdv at *
    rw [a i]
    grind only
  have r := dpBudget peak j l s
  have t := dpLower peak m lo k s
  grind only

/-!
## An instance with no slack

At a single depot each decision returns to the depot. One action pays (1 − d)c every time. The other pays −(1 − d)b. Use the zero table as a report. The experiment separates the cumulative cost of two errors with opposite signs. It is especially transparent when b and c are both positive and the discount is close to one.
-/

def dpLoop (d b c : Rat) (a : 0 ≤ d) (h : d < 1) :
    DpModel Unit Bool where
  d := d
  low := a
  high := h
  r _ j := if j then (1-d)*c else -(1-d)*b
  P s _ := dpPoint s
  law s _ := dpPointLaw s

/-!
**Exercise 22.4 · Both charges can be necessary.** In the single depot problem with b,c ≥ 0, show that the two constant policies have values c and −b respectively. At the zero table verify the upper allowance (1 − d)c for every action and the exact lower residual −(1 − d)b for the second policy. Show that the value gap is b + c.

**Solution.** For either action, substitute its proposed constant value into the update. The immediate reward restores exactly the amount removed by discounting. At zero, each score reduces to its reward. The second reward is nonpositive and the first nonnegative. This checks the upper test and gives equality in the lower test. Subtraction gives the asserted gap.
-/

theorem dpSharp (d b c : Rat) (a : 0 ≤ d) (h : d < 1)
    (l : 0 ≤ b) (r : 0 ≤ c) :
    let N := dpLoop d b c a h
    DpEval N (fun _ => true) (fun _ => c) ∧
    DpEval N (fun _ => false) (fun _ => -b) ∧
    (∀ s j, dpAdv N (fun _ => 0) s j ≤ (1-d)*c) ∧
    dpAdv N (fun _ => 0) () false = -(1-d)*b ∧
    c - (-b) = b + c := by
  have z : 0 ≤ 1 - d := by grind
  have k := Rat.mul_nonneg z l
  have m := Rat.mul_nonneg z r
  simp only [DpEval, dpAdv, dpQ, dpLoop, dpPoint]
  refine ⟨fun _ => ?_, fun _ => ?_, ?_, ?_, ?_⟩
  · grind only
  · grind only
  · intro _ j
    cases j <;> grind
  · grind only
  grind only


/-!
# 23. An approximate greedy step

A policy iteration system has two expensive tasks. It must estimate the continuation table and search the actions for a high score. A team with a limited computation budget can choose which task to refine. To make this decision, it helps to separate the errors made in these two tasks and follow both through one full policy update.

## The two allowances

Let v be the exact evaluation of the old policy p. The search uses x instead. A band of width e around v means that x ≤ v + e and v ≤ x + e everywhere. A policy q is within η of greedy for x if each score is at most the chosen score plus η. These are deterministic conditions on the returned tables and actions. When x is random, the conclusions apply on any outcome where the conditions hold. The calculation gives no probability for that event.

The comparisons are about scores at a common state. An error in the continuation is first read by a law, then multiplied by d. Errors in the maximization are already measured in the units of an immediate reward.
-/

def DpBand (x v : DpTable S) (e : Rat) : Prop :=
  (∀ s, x s ≤ v s + e) ∧ (∀ s, v s ≤ x s + e)

def DpNear (M : DpModel S A) (q : S → A)
    (x : DpTable S) (η : Rat) : Prop :=
  ∀ s a, dpQ M x s a ≤ dpQ M x s (q s) + η

/-!
**Exercise 23.1 · A one-sided score estimate.** If x ≤ y + e everywhere, show Q(x,s,a) ≤ Q(y,s,a) + de for each state and action.

**Solution.** Lemma 16.4 bounds the reading of x by the reading of y plus e. Multiply by the nonnegative discount, distribute, and add the common reward.
-/

theorem dpQBound (M : DpModel S A) {e : Rat}
    (h : ∀ s, x s ≤ y s + e) (s : S) (a : A) :
    dpQ M x s a ≤ dpQ M y s a + M.d*e := by
  have k := Rat.mul_le_mul_of_nonneg_left
    (dpShift (M.law s a) h) M.low
  unfold dpQ
  grind only

/-!
**Proposition 23.2 · Transfer of approximate greediness.** Suppose x is in a band of width e around v and q is within η of greedy for x. Then q is within η + 2de of greedy for v.

**Proof.** Compare an arbitrary action at v with the same action at x, paying de. Compare that action at x with the chosen action at x, paying η. Return to v on the chosen action, paying de once more. The first and last comparisons use opposite sides of the band.
-/

theorem dpTransfer {e η : Rat} (h : DpBand x v e)
    (g : DpNear M q x η) :
    DpNear M q v (η + 2*M.d*e) := by
  intro s a
  have j := dpQBound M h.2 s a
  have k := g s a
  have t := dpQBound M h.1 s (q s)
  grind only

/-!
## A step can go backward

Put δ = η + 2de, or use any direct estimate δ for the greedy defect at v. An error in the choice of action can be made on every return to a state. It is therefore natural to reserve b units of value with δ ≤ (1 − d)b, just as in the residual calculation.

**Exercise 23.3 · Limiting a backward step.** Assume Peak(S). Suppose v evaluates p and w evaluates q. If q is within δ of greedy for v and δ ≤ (1 − d)b, prove v ≤ w + b everywhere.

**Solution.** Test the near-greedy condition against the action p(s), whose score is v(s). Thus the residual of v for q is at least −δ. Apply the lower check of Exercise 22.2 with v as the submitted table.
-/

theorem dpDrop (peak : DpPeak S)
    (a : DpEval M p v) (c : DpEval M q w)
    {δ b : Rat} (g : DpNear M q v δ)
    (h : δ ≤ (1-M.d)*b) : ∀ s, v s ≤ w s + b := by
  apply dpLower peak c _ h
  intro s
  have k := g s (p s)
  rw [a s] at k
  unfold dpRes dpAdv
  grind only

/-!
## A step toward a benchmark

Take a fixed benchmark policy j with evaluation u. It might be a certified optimum. It might simply be the best policy whose evaluation is available to the planner. Suppose its lead over the current policy is at most D at every state. Can the entire previous lead persist after a greedy step?

A direct comparison of w and u through the lower check might charge a long sequence of bad decisions. The near-greedy property lets us do better by spending the uncertainty in the choice of the first action only once, then using the backward step estimate for the continuation.

**Theorem 23.4 · Contraction with an allowance.** Under the hypotheses of Exercise 23.3 let u evaluate j and assume u ≤ v + D pointwise. Then u ≤ w + dD + b pointwise.

**Proof.** Write u as the score of j with continuation u. Replacing u by v costs at most dD. At v the score of j is at most that of q plus δ. Replacing v by w in the score of q costs at most db by Exercise 23.3. The final score equals w. Since δ + db ≤ b the total charge is at most dD + b.
-/

theorem dpStep (peak : DpPeak S) {j : S → A}
    (a : DpEval M p v) (c : DpEval M q w)
    (t : DpEval M j u) {δ b D : Rat}
    (g : DpNear M q v δ) (h : δ ≤ (1-M.d)*b)
    (z : ∀ s, u s ≤ v s + D) (s : S) :
    u s ≤ w s + M.d*D + b := by
  have i := dpQBound M z s (j s)
  rw [t s] at i
  have l := g s (j s)
  have k := dpQBound M (dpDrop peak a c g h) s (q s)
  rw [c s] at k
  grind only


/-!
# 24. Error across several improvements

A planner often trains with rough estimates early and spends more on evaluation before deployment. An analysis that replaces every error by the largest one observed can give a misleading picture of this schedule. The first defect might have occurred many improvements ago. The most recent one has had no opportunity to decay.

## An allowance for each improvement

Index policies and their true values by i starting at zero. At step i a search produces the next policy, with defect at most δᵢ relative to the true current table. Let bᵢ pay that defect in the sense δᵢ ≤ (1 − d)bᵢ. For a fixed benchmark, start with a uniform bound D on its lead, and update the bound by multiplying it by d and then adding bᵢ.

The tables used in an actual search need never equal the true tables. The proof takes the true evaluations as witnesses and uses the near-greedy inequalities to connect them. The witnesses are mathematical inputs. Whether an algorithm can estimate the budgets from the observed data is an additional problem.
-/

def dpRoll (d D : Rat) (b : Nat → Rat) : Nat → Rat
  | 0 => D
  | i+1 => d * dpRoll d D b i + b i

/-!
**Theorem 24.1 · A schedule of errors.** Assume Peak(S) and evaluations vᵢ of policies pᵢ. Suppose p at i + 1 is within δᵢ of greedy for vᵢ, with δᵢ ≤ (1 − d)bᵢ. If u evaluates a benchmark and u ≤ v₀ + D everywhere, then u ≤ vₙ + Rₙ everywhere, where R₀ = D and R at i + 1 equals dRᵢ + bᵢ.

**Proof.** The initial condition supplies the base case. Given the bound at i, apply Theorem 23.4 with current value vᵢ, next value at i + 1 and budget bᵢ. Regroup the two charges after the new value. Their sum is exactly the next entry of the recursion.
-/

theorem dpSchedule (peak : DpPeak S) {j : S → A}
    {p : Nat → S → A} {v : Nat → DpTable S}
    (a : ∀ i, DpEval M (p i) (v i)) (t : DpEval M j u)
    {δ b : Nat → Rat} {D : Rat}
    (g : ∀ i, DpNear M (p (i+1)) (v i) (δ i))
    (h : ∀ i, δ i ≤ (1-M.d)*b i)
    (z : ∀ s, u s ≤ v 0 s + D) (n : Nat) :
    ∀ s, u s ≤ v n s + dpRoll M.d D b n := by
  induction n with
  | zero => exact z
  | succ i ih =>
    intro s
    have k := dpStep peak (a i) (a (i+1)) t
      (g i) (h i) ih s
    rw [dpRoll, ← Rat.add_assoc]
    exact k

/-!
## Two schedules worth comparing

If bᵢ is a constant b, it is convenient to parametrize b as (1 − d)W. Here W is the level of a budget that exactly reproduces itself in one more iteration. The difference of the initial budget from W can have either sign. An initially sharp guarantee can deteriorate toward W while a poor one improves toward it.

**Exercise 24.2 · A constant charge.** For a charge (1 − d)W at every step, show that the budget after n steps is W + dⁿ(D − W).

**Solution.** At zero the power is one and the expression gives D. Substitute the expression at i into the recursion. The two contributions dW and (1 − d)W combine to W. The other term acquires one more factor of d.
-/

theorem dpFlat (d D W : Rat) (n : Nat) :
    dpRoll d D (fun _ => (1-d)*W) n =
      W + d^n*(D-W) := by
  induction n with
  | zero =>
    rw [dpRoll, Rat.pow_zero]
    grind only
  | succ i ih =>
    rw [dpRoll, ih, Rat.pow_succ]
    grind only

/-!
Now compare two schedules carrying the same future charges. A difference in the budget at the comparison date summarizes all the discrepancies in the earlier charges. A date here is an iteration number. It has no connection to the number of transitions made by a robot during a single evaluation.

**Exercise 24.3 · Forgetting an early charge.** For two initial bounds D and E followed by the same sequence of charges, prove that the difference of the budgets after n steps is dⁿ(D − E).

**Solution.** At zero this is the difference of the initial entries. For a successor step, subtract the recursions. The common charge cancels. Factor d out of the remaining terms and apply the induction hypothesis to the preceding difference.
-/

theorem dpForget (d D E : Rat) (b : Nat → Rat) (n : Nat) :
    dpRoll d D b n - dpRoll d E b n = d^n*(D-E) := by
  induction n with
  | zero =>
    rw [dpRoll, dpRoll, Rat.pow_zero]
    grind only
  | succ i ih =>
    rw [dpRoll, dpRoll, Rat.pow_succ]
    rw [show d^i*d*(D-E) = d*(d^i*(D-E)) by grind only]
    rw [← ih]
    grind only

/-!
## A guarantee in terms of search accuracy

The two occurrences of 1 − d in the next test have different origins. First, one greedy error may matter on repeated visits while a policy is being evaluated. Second, successive policy improvements each add to an existing budget. Both effects appear even if the procedure uses the same accuracy settings at every step.

**Corollary 24.4 · The uniform error bound.** Assume Peak(S), evaluations as in Theorem 24.1 and the same initial bound. Suppose each search uses a table xᵢ in a band of width e around vᵢ and returns a policy within η of greedy for xᵢ. If η + 2de ≤ (1 − d)²W, then u(s) ≤ vₙ(s) + W + dⁿ(D − W) at every state.

**Proof.** Transfer the search guarantees to the true values by Proposition 23.2. The resulting defect is covered by b = (1 − d)W at each step. Use the schedule theorem and insert the expression from Exercise 24.2. Regroup the sum.
-/

theorem dpUniform (peak : DpPeak S) {j : S → A}
    {p : Nat → S → A} {v x : Nat → DpTable S}
    (a : ∀ i, DpEval M (p i) (v i)) (t : DpEval M j u)
    {e η D W : Rat} (l : ∀ i, DpBand (x i) (v i) e)
    (g : ∀ i, DpNear M (p (i+1)) (x i) η)
    (h : η + 2*M.d*e ≤ (1-M.d)^2*W)
    (z : ∀ s, u s ≤ v 0 s + D) (n : Nat) (s : S) :
    u s ≤ v n s + W + M.d^n*(D-W) := by
  have k (i : Nat) :
      η + 2*M.d*e ≤ (1-M.d)*((1-M.d)*W) := by
    grind only
  have m := dpSchedule (b := fun _ => (1-M.d)*W)
    peak a t (fun i => dpTransfer (l i) (g i)) k z n s
  rw [dpFlat, ← Rat.add_assoc] at m
  exact m


/-!
# 25. When the action is stable

An overnight evaluation updates every quoted depot value. The dispatch team would like to know which routes might change in the morning. A small error in the values need not imply agreement of the chosen actions. Two destinations could have nearly the same score. A large gap between the best and the second best choice can make a particular action much easier to certify.

**Figure 25 · Separated action scores.** A perturbation smaller than half the gap leaves the better action unchanged. Both bands have the same radius.

## A local exclusion test

Suppose the candidate policy q is within η of greedy at the submitted table x and suppose x is within e of a reference table v. An auditor can test the chosen action against any other action at the reference table. The auditor does not need to know which reference action is best. This is helpful if some comparisons have a much tighter numerical bound than others.

**Proposition 25.1 · Excluding an action.** Under these two error bounds, suppose action a at state s scores strictly more at v than the score of action b plus η + 2de. Then q(s) cannot equal b.

**Proof.** Transfer approximate greediness from x to v and compare with a. If the chosen action were b, the transferred inequality would contradict the strict gap.
-/

theorem dpExclude {e η : Rat} (l : DpBand x v e)
    (g : DpNear M q x η) (s : S) (a b : A)
    (h : dpQ M v s b + (η + 2*M.d*e) < dpQ M v s a) :
    q s ≠ b := by
  intro k
  have m := dpTransfer l g s a
  rw [k] at m
  grind only

/-!
## Recovering a policy from approximate values

A strict gap for every rejected action is a condition on the model, reference table and proposed winners. In a problem with many states, having a common positive numerical lower bound on all these gaps is a substantial assumption. We can formulate the result by comparing each gap separately with the required tolerance. At a state with only one action, the condition has no comparisons to make.

**Exercise 25.2 · Exact recovery.** Let p and v be certified. Suppose x is in a band of width e around v and q is within η of greedy for x. At every state require each action different from p(s) to have score at v strictly below v(s) − (η + 2de). Prove q = p.

**Solution.** Fix s. If q(s) differs from p(s), its score obeys the strict bound. Replace v(s) by the score of p(s), using evaluation. Proposition 25.1 would exclude the very action chosen by q. The actions therefore agree at every state.
-/

theorem dpRecover (c : DpCert M p v)
    {e η : Rat} (l : DpBand x v e)
    (g : DpNear M q x η)
    (h : ∀ s a, a ≠ p s →
      dpQ M v s a < v s - (η + 2*M.d*e)) : q = p := by
  funext s
  by_cases k : q s = p s
  · exact k
  have j := h s (q s) k
  have t : dpQ M v s (q s) + (η + 2*M.d*e) <
      dpQ M v s (p s) := by
    rw [c.1 s]
    grind only
  exact False.elim (dpExclude l g s _ _ t rfl)

/-!
## A tie caused by estimation

A two-state problem makes the strictness requirement visible. Label the states and actions false and true. Either action sends the robot to the state bearing that action's name. The immediate reward for false is zero and the immediate reward for true is −1, independent of the departure state. Take d = 1/2.

The reference policy always takes false. For an estimated table, assign −1 to the destination false and 1 to true. The two destinations thus carry errors of opposite signs. The construction lets the two charges de in the transfer estimate be spent on different destinations.
-/

def dpFork : DpModel Bool Bool where
  d := 1/2
  low := by grind
  high := by grind
  r _ a := if a then -1 else 0
  P _ a := dpPoint a
  law _ a := dpPointLaw a

def dpEstimate (s : Bool) : Rat := if s then 1 else -1

/-!
**Exercise 25.3 · The reference gap.** Prove that always taking false with the zero table is certified in the two-state problem. Compute the score of true at the zero table and verify that the estimated table lies in a band of width one around zero.

**Solution.** With continuation zero the two scores are 0 and −1, so false attains the maximum and reproduces the table. At each destination the estimated entry differs from zero by either one or minus one. Both inequalities in the definition of a band follow.
-/

theorem dpForkGap :
    DpCert dpFork (fun _ => false) (fun _ => 0) ∧
    (∀ s, dpQ dpFork (fun _ => 0) s true = -1) ∧
    DpBand dpEstimate (fun _ => 0) 1 := by
  refine ⟨⟨fun _ => ?_, ?_⟩, fun _ => ?_, ?_, ?_⟩
  · grind [dpQ, dpPoint, dpFork, dpEstimate]
  · intro _ a
    cases a <;>
      grind [dpQ, dpPoint, dpFork, dpEstimate]
  · grind [dpQ, dpPoint, dpFork, dpEstimate]
  · intro s
    cases s <;>
      grind [dpQ, dpPoint, dpFork, dpEstimate]
  intro s
  cases s <;>
      grind [dpQ, dpPoint, dpFork, dpEstimate]

/-!
The gap here is one. With e = 1 and η = 0, the tolerance η + 2de is also one. A procedure that resolves ties in favor of true can change every action even when it performs exact maximization at its input table.

**Counterexample 25.4 · Equality at the threshold.** At the estimated table both scores equal −1/2. Always taking true is greedy for that table and has true evaluation −2 everywhere.

**Proof.** The score of false is half of −1, while the score of true adds half of 1 to the immediate reward −1. Thus either action maximizes. For the policy taking true forever, the proposed value −2 gives immediate reward −1 plus discounted continuation −1, which reproduces −2 at either state.
-/

theorem dpForkTie :
    (∀ s a, dpQ dpFork dpEstimate s a = -1/2) ∧
    DpGreedy dpFork (fun _ => true) dpEstimate ∧
    DpEval dpFork (fun _ => true) (fun _ => -2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ a
    cases a <;>
      grind [dpQ, dpPoint, dpFork, dpEstimate]
  · intro _ a
    cases a <;>
      grind [dpQ, dpPoint, dpFork, dpEstimate]
  intro _
  grind [dpQ, dpPoint, dpFork, dpEstimate]


/-!
# 26. Discounted occupancy

The robot starts each shift at a particular hub. Improving a distant depot might have no effect on the value at this hub. Conversely a small cost at a frequently visited stop can matter a great deal. A statewise maximum treats the two stops in the same way. To retain the starting law and the visitation pattern, we introduce a second way to read tables.

## Flow measured by test functions

Let μ be a law of initial states. For a fixed policy p write Pₚf for the table whose entry at s is the expected next reading of f under action p(s). An unnormalized discounted occupancy D reads a table of per-visit costs. It is additive, homogeneous for every rational multiplier and order preserving. We require the balance equation

D f = μ f + d D(Pₚf)

for every table f. The first term reads the initial visit. The second reads the costs passed on by all departures, each discounted one more step. This definition uses a test function in place of an explicit list of state weights. When the input is an indicator it asks for the balance of one region. When the input is a value function, many reward terms will cancel.

An occupancy certificate means a reader together with these checks for a particular starting law and policy. The existence of such a certificate will be a hypothesis in the general comparison theorem. We will construct certificates for two competing policies later.
-/

def dpNext (M : DpModel S A) (p : S → A)
    (f : DpTable S) : DpTable S :=
  fun s => M.P s (p s) f

structure DpLoad (D : DpRead S) : Prop where
  add : ∀ f g, D (fun s => f s + g s) = D f + D g
  mul : ∀ c f, D (fun s => c * f s) = c * D f
  mono : ∀ f g, (∀ s, f s ≤ g s) → D f ≤ D g

structure DpOcc (M : DpModel S A) (p : S → A)
    (μ D : DpRead S) : Prop extends DpLoad D where
  start : DpLaw μ
  flow : ∀ f, D f = μ f + M.d * D (dpNext M p f)

variable {μ D E : DpRead S}

/-!
**Exercise 26.1 · A pair of weights.** For any states i and j and nonnegative weights a and b, prove that the reader f ↦ af(i) + bf(j) satisfies the three load properties of additivity, homogeneity and order preservation.

**Solution.** Expand the weighted sum. Addition and scalar multiplication distribute through both terms. For the order condition, multiply the pointwise inequalities at i and j by a and b respectively and add the resulting inequalities.
-/

theorem dpWeights (i j : S) {a b : Rat}
    (l : 0 ≤ a) (r : 0 ≤ b) :
    DpLoad (fun f => a*f i + b*f j) := by
  constructor
  · intro f g
    grind only
  · intro c f
    grind only
  · intro f g h
    have u := Rat.mul_le_mul_of_nonneg_left (h i) l
    have v := Rat.mul_le_mul_of_nonneg_left (h j) r
    grind only

/-!
## Do the weights add to one?

An empirical frequency is usually normalized by the number of visits. The occupancy in the flow equation uses the original units of a return. Its scale has to be derived before such a frequency can be substituted in any comparison.

**Proposition 26.2 · The cost of a constant.** For an occupancy D and any constant c, the reading of the constant table multiplied by 1 − d is c.

**Proof.** A transition law returns c at each state, so the table of next readings equals the original constant table. The starting law also returns c. Insert these facts in the balance equation and move the discounted term to the left.
-/

theorem dpMass (o : DpOcc M p μ D) (c : Rat) :
    (1-M.d)*D (fun _ => c) = c := by
  have h : dpNext M p (fun _ => c) = (fun _ => c) := by
    funext s
    exact (M.law s (p s)).unit c
  have k := o.flow (fun _ => c)
  rw [h, o.start.unit] at k
  grind only

/-!
**Exercise 26.3 · A uniform occupancy bound.** If f ≤ e everywhere and e ≤ (1 − d)b, prove D f ≤ b for an occupancy D.

**Solution.** By order preservation it suffices to read the constant e. Its reading multiplied by 1 − d equals e by Proposition 26.2. Compare with the budget and cancel the strictly positive factor.
-/

theorem dpLoadBound (o : DpOcc M p μ D)
    {f : DpTable S} {e b : Rat}
    (h : ∀ s, f s ≤ e) (k : e ≤ (1-M.d)*b) : D f ≤ b := by
  apply Rat.le_trans (o.mono f (fun _ => e) h)
  have t := M.high
  apply Rat.le_of_mul_le_mul_left _
    (show 0 < 1-M.d by grind)
  rw [dpMass o e]
  exact k

/-!
## Reading the reward

The evaluation equation and the balance equation describe opposite sides of one calculation. The former sends values back to the state of departure. The latter counts the visits generated by those departures. The following identity is useful when comparing independently computed tables of values and occupancies.

**Theorem 26.4 · Two measurements of a return.** Let v evaluate p and D be its occupancy from μ. Then the initial reading μ v equals D applied to the table of immediate rewards of p.

**Proof.** The evaluation equation writes v as the reward table plus d times Pₚv. Apply D and use linearity. The result and the balance equation for v both express D v as a sum with the same term d D(Pₚv). Subtract it to identify the other terms.
-/

theorem dpReturn (a : DpEval M p v) (o : DpOcc M p μ D) :
    μ v = D (fun s => M.r s (p s)) := by
  let r := fun s => M.r s (p s)
  have k : (fun s => r s + M.d*dpNext M p v s) = v :=
    funext a
  have j := o.add r (fun s => M.d*dpNext M p v s)
  rw [k, o.mul, o.flow v] at j
  change μ v = D r
  grind only


/-!
# 27. The performance difference

Suppose a candidate policy q moves work toward depots where it appears especially effective. A report summarizes the gain by reading the candidate advantages under the old visitation frequencies. The report uses a sensible baseline. Has it used the right occupancy?

**Figure 27 · The law that reads the advantage.** The new occupancy weights the advantage of the new policy relative to the old value. The scalar output measures performance change.

## The cost of an arbitrary reference table

It is helpful to answer a more general question first. Fix a policy and its occupancy D. Submit any table x, even one produced by a different model. A critic at each depot can check one step and record the residual. The signed total of these local errors under D has a particularly simple meaning. The cancellation uses the same law at departure in the residual and in the occupancy equation.

**Theorem 27.1 · Exact residual accounting.** Suppose v evaluates p and D is its occupancy from μ. For any x, the reading under D of the residual of x for p equals μ v − μ x.

**Proof.** Add x back to the residual to obtain the reward table plus d times Pₚx. Apply D and expand by linearity. The reward term reads μ v by Theorem 26.4. The balance equation for x identifies the remaining discounted term as D x − μ x. Cancel D x on the two sides.
-/

theorem dpAccount (a : DpEval M p v) (o : DpOcc M p μ D)
    (x : DpTable S) : D (dpRes M p x) = μ v - μ x := by
  let r := fun s => M.r s (p s)
  have k : (fun s => dpRes M p x s + x s) =
      (fun s => r s + M.d * dpNext M p x s) := by
    funext s
    unfold dpRes dpAdv dpQ r dpNext
    grind only
  have h := o.add (dpRes M p x) x
  rw [k, o.add r (fun s => M.d*dpNext M p x s),
      o.mul, o.flow x] at h
  have t : μ v = D r := dpReturn a o
  grind only

/-!
## The law of the replacement

Let v evaluate the incumbent p, and let w evaluate the candidate q. Use v as the reference table for q. The residual at s is then precisely the advantage of a single candidate decision with continuation v. The candidate's advantage can depend on an action the incumbent never takes, so knowing the occupancy of either policy does not by itself supply all the inputs to this calculation.

**Theorem 27.2 · Performance difference.** If v evaluates p, w evaluates q and E is the occupancy of q from μ, then the change μ w − μ v equals E applied to the advantages of q relative to v.

**Proof.** Apply the residual identity to q with reference v and reverse the equality. No occupancy of p appears. Evaluation of p gives the right-hand table its interpretation as an advantage over the incumbent.
-/

theorem dpPerformance (_a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M q μ E) :
    μ w - μ v = E (fun s => dpAdv M v s (q s)) :=
  (dpAccount b o v).symm

/-!
## Reusing an imperfect critic

An evaluator may have only an estimated table x in place of v. On using x as a baseline, the old policy can have its own nonzero residual. Ignoring this term can change the sign of an estimated advantage. With both occupancy witnesses one can make a correction exactly. This is an algebraic identity for the true model. Sampling either witness introduces a separate source of error.

**Exercise 27.3 · A common reference.** Suppose v and w evaluate p and q, whose occupancies from μ are D and E. For every x, show that the reading of its candidate residual under E minus the reading of its incumbent residual under D equals μ w − μ v.

**Solution.** The two readings are μ w − μ x and μ v − μ x by Theorem 27.1. The common initial reading cancels on subtraction. The two residuals need not cancel pointwise.
-/

theorem dpCommon (a : DpEval M p v) (b : DpEval M q w)
    (l : DpOcc M p μ D) (r : DpOcc M q μ E)
    (x : DpTable S) :
    E (dpRes M q x) - D (dpRes M p x) = μ w - μ v := by
  rw [dpAccount b r, dpAccount a l]
  grind only

/-!
## Certifying a gain from only part of the table

A statewise improvement theorem would insist that every affected state passes a nonnegative test. In an initial-law comparison it can be worthwhile to accept losses at some depots. Suppose an analyst has a conservative lower table f for the candidate advantages. The values of f can be negative. What matters is the signed total under the candidate occupancy. A second conservative bound might be all that is available for this total.

**Exercise 27.4 · A signed lower certificate.** Under the hypotheses of Theorem 27.2, let f be a pointwise lower bound on the candidate advantages. Show that any number c with c ≤ E f satisfies μ v + c ≤ μ w.

**Solution.** The order property of the occupancy gives E f at most the reading of the actual advantage. The performance difference identifies that reading with μ w − μ v. Combine the inequalities and add μ v.
-/

theorem dpSigned (a : DpEval M p v) (b : DpEval M q w)
    (o : DpOcc M q μ E) (f : DpTable S) (c : Rat)
    (h : ∀ s, f s ≤ dpAdv M v s (q s)) (k : c ≤ E f) :
    μ v + c ≤ μ w := by
  have j := o.mono f (fun s => dpAdv M v s (q s)) h
  rw [← dpPerformance a b o] at j
  grind only


/-!
# 28. Moving the sampling law

The old policy has generated a large archive of trips. The candidate has yet to be deployed. Computing a candidate occupancy can be as difficult as solving a new evaluation problem. Could an analyst keep the old occupancy and pay for the change of law in a way that can be checked before deployment?

## A local identity

Write Δ = w − v for the change of value at every state and A for the table of candidate advantages relative to v. In this chapter the action type is still arbitrary. The letter A in the formulas for advantages denotes a table. We use P and R for the old and candidate transition operators.

-/

def dpDelta (w v : DpTable S) : DpTable S :=
  fun s => w s - v s

/-!
**Exercise 28.1 · One step of the change.** If w evaluates q, show that Δ = A + dRΔ for every v.

**Solution.** Use linearity of the transition reading to replace the reading of Δ by the difference of the readings of w and v. Adding the candidate advantage cancels the two terms containing the reading of v. The reward and the discounted reading of w combine into w by evaluation, leaving w − v.
-/

theorem dpLocal (b : DpEval M q w) (v : DpTable S) :
    dpDelta w v = fun s =>
      dpRes M q v s + M.d * dpNext M q (dpDelta w v) s := by
  funext s
  have h := b s
  unfold dpNext dpRes dpAdv dpDelta dpQ
  unfold dpQ at h
  rw [dpDiff (M.law s (q s))]
  grind only

/-!
## A correction charged to the old visits

Let D be the old occupancy. Call D A the surrogate gain. The word surrogate is important. We have replaced the occupancy in the performance difference while keeping the advantages fixed. The correction below reads the change in transition law against Δ itself. When the two policies have identical transition laws the correction vanishes, even if their rewards differ.

**Theorem 28.2 · The exact correction.** Suppose v and w evaluate p and q and D is the occupancy of p from μ. Then μ w − μ v equals D A plus d times the difference D(RΔ) − D(PΔ).

**Proof.** Read the identity of Exercise 28.1 with D and expand by linearity. By flow the same reading of Δ equals μ Δ + d D(PΔ). Equate the two expressions, separate μ Δ and apply linearity of the initial law to the difference w − v.
-/

theorem dpCorrect (_a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M p μ D) :
    μ w - μ v = D (dpRes M q v) + M.d *
      (D (dpNext M q (dpDelta w v)) -
       D (dpNext M p (dpDelta w v))) := by
  let z := dpDelta w v
  have k := o.add (dpRes M q v)
    (fun s => M.d * dpNext M q z s)
  rw [← dpLocal b v, o.mul, o.flow (dpDelta w v)] at k
  have m : μ z = μ w - μ v := dpDiff o.start w v
  unfold z at *
  grind only

/-!
## Bounding the unknown test function

The exact correction contains the unknown new value. To make progress, first find a class of tables guaranteed to contain Δ. Then bound the change of the transition laws against every member of that class. This trades a single inaccessible expression for a uniform condition on a model change.

**Exercise 28.3 · An envelope from advantages.** Assume Peak(S). Let v and w evaluate p and q. If the candidate advantages lie in the interval from −e to e and e ≤ (1 − d)B, prove w − v lies between −B and B everywhere.

**Solution.** For the upper bound compare w with v under q. The residual of w is zero, leaving the upper advantage test. For the lower bound use the lower check for q with table v and the lower advantage test. Rearrange the two comparisons.
-/

theorem dpEnvelope (peak : DpPeak S) (_a : DpEval M p v)
    (b : DpEval M q w) {e B : Rat}
    (h : ∀ s, -e ≤ dpRes M q v s ∧ dpRes M q v s ≤ e)
    (l : e ≤ (1-M.d)*B) (s : S) :
    -B ≤ dpDelta w v s ∧ dpDelta w v s ≤ B := by
  have k (i : S) : dpRes M q v i - dpRes M q w i ≤ e := by
    have j := (h i).2
    unfold dpRes dpAdv at *
    rw [b i]
    grind only
  have j := dpBudget peak k l s
  have m := dpLower peak b (fun i => (h i).1) l s
  unfold dpDelta
  grind only

/-!
## A conservative deployment test

For a lower guarantee on the true gain, we only need to control a decrease in the reading of Δ as the transition changes from P to R. Suppose the transition comparison is available uniformly over the envelope. The following result charges the loss against a single scalar budget T. The budget is in units of a total return before discounting one more step.

**Theorem 28.4 · A sufficient margin.** Under the hypotheses of Exercise 28.3 suppose P f ≤ R f + τ at every state for every table between −B and B. If τ ≤ (1 − d)T, then μ v + D A ≤ μ w + dT for the occupancy D of p from μ.

**Proof.** Apply the transition comparison to Δ by the envelope result. Read the inequality using D. The constant τ costs at most T by mass balance, so D(PΔ) ≤ D(RΔ) + T. Multiply by the nonnegative discount and use the exact correction formula. This bounds how much the surrogate gain can overstate the true gain.
-/

theorem dpMargin (peak : DpPeak S) (a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M p μ D) {e B τ T : Rat}
    (h : ∀ s, -e ≤ dpRes M q v s ∧ dpRes M q v s ≤ e)
    (l : e ≤ (1-M.d)*B)
    (r : ∀ f, (∀ s, -B ≤ f s ∧ f s ≤ B) →
      ∀ s, dpNext M p f s ≤ dpNext M q f s + τ)
    (t : τ ≤ (1-M.d)*T) :
    μ v + D (dpRes M q v) ≤ μ w + M.d*T := by
  let z := dpDelta w v
  have j := o.mono (dpNext M p z)
    (fun s => dpNext M q z s + τ)
    (r z (dpEnvelope peak a b h l))
  rw [o.add (dpNext M q z) (fun _ => τ)] at j
  have c := dpLoadBound o (f := fun _ => τ)
    (fun _ => Rat.le_refl) t
  have m := Rat.mul_le_mul_of_nonneg_left
    (show D (dpNext M p z) ≤ D (dpNext M q z) + T
      by grind only) M.low
  have k := dpCorrect a b o
  unfold z at m
  grind only


/-!
# 29. A two-state deployment test

A dispatcher proposes a bonus route from the home depot H. It pays one unit immediately. With probability t the robot ends up in a trap T, a distant depot from which it cannot return. With the remaining probability it is ready for another decision at H. A trip out of the trap is impossible under either dispatch rule.

**Figure 29 · A route into the trap.** The proposed policy enters T from H with probability t. At T it keeps paying the charge. The old rule started at H stays there.

The old action at each state is to stay where the robot is for zero reward. The new action at H takes the bonus route. The new action at T also stays put, but incurs a charge L each period. Consider the policies which always use the old action and always use the new action. Start at H and discount by one half. The question is whether the immediate bonus covers the liability of a continuing commitment to the new policy.

## Encoding the two decisions

Use false for H and true for T. In an action position false means the old action and true the new action. Keep L rational with either sign, so that the same calculations also cover a payment at T. The probability t ranges over the full closed unit interval, including zero. The arithmetic below never divides by t when checking the policies.
-/

def dpRoute (t : Rat) (s a : Bool) : DpRead Bool :=
  if a then
    if s then dpPoint true
    else dpBlend t (dpPoint false) (dpPoint true)
  else dpPoint s

/-!
**Exercise 29.1 · Admissible destinations.** Check that the destination reader for every state and action is a law whenever 0 ≤ t ≤ 1.

**Solution.** The old action uses the point reader at the current state. From T the new action also uses this point reader. The remaining pair uses a mixture of the two point readers with parameter t. Proposition 16.2 gives all four requirements on that mixture.
-/

theorem dpRouteLaw {t : Rat} (l : 0 ≤ t) (h : t ≤ 1)
    (s a : Bool) : DpLaw (dpRoute t s a) := by
  cases a
  · exact dpPointLaw s
  cases s
  · exact dpBlendLaw (dpPointLaw _) (dpPointLaw _) l h
  exact dpPointLaw true

def dpDepot (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpModel Bool Bool where
  d := 1/2
  low := by grind
  high := by grind
  r s a := if a then (if s then -L else 1) else 0
  P := dpRoute t
  law := dpRouteLaw l h

def dpOld : Bool → Bool := fun _ => false
def dpNew : Bool → Bool := fun _ => true
def dpHome : DpRead Bool := dpPoint false
def dpPast : DpRead Bool := fun f => 2*f false

/-!
## A log concentrated at home

Under the old policy a log started at H contains no visits to T. The value at T nevertheless has a precise meaning in the model. We have specified what the incumbent would do if it were started there. Every reward would still be zero.

**Exercise 29.2 · The incumbent witnesses.** Verify that the zero table evaluates the old policy and that the reader D f = 2f(H) is its occupancy from H.

**Solution.** Reading the zero continuation under the old action gives zero at either state. For the occupancy take weights 2 and 0 on H and T. The initial law is the point reader at H. The discounted continuation in the balance equation contributes half of twice f(H), so the initial and continuation terms sum to 2f(H).
-/

theorem dpIncumbent (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpEval (dpDepot t L l h) dpOld (fun _ => 0) ∧
    DpOcc (dpDepot t L l h) dpOld dpHome dpPast := by
  constructor
  · intro s
    change (0 : Rat) + 1/2*0 = 0
    grind only
  have k : dpPast = fun f => 2*f false + 0*f true := by
    funext f
    unfold dpPast
    grind only
  constructor
  · rw [k]
    exact dpWeights _ _ (by grind) Rat.le_refl
  · exact dpPointLaw false
  intro f
  change 2*f false = f false + 1/2*(2*f false)
  grind only

/-!
## The candidate weights

Let z = 2/(1 + t). The proposed weight at H is z. It accounts for an initial unit of mass and half the fraction 1 − t of the previous home mass. The weight at T is tz. Its balance includes both arrivals from H and returns from T. Writing the equations for a general test table checks both flows simultaneously.
-/

def dpVisits (t : Rat) : Rat := 2/(1+t)

def dpFuture (t : Rat) : DpRead Bool :=
  fun f => dpVisits t * f false + t * dpVisits t * f true

/-!
**Proposition 29.3 · Candidate occupancy weights.** The new policy has occupancy E f = zf(H) + tzf(T) from H. The weights satisfy (1 + t)z = 2 and z > 0.

**Proof.** Since 1 + t is positive we may multiply the proposed home weight by it and recover 2. Thus z is positive and tz is nonnegative. These weights give a load. The right side of the flow equation reads f(H) plus half of z times the mixture at H plus half of tz times f(T). Its coefficient on f(T) is tz. Its coefficient on f(H) is 1 + z(1 − t)/2, equal to z by the equation for z.
-/

theorem dpCandidate (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpOcc (dpDepot t L l h) dpNew dpHome (dpFuture t) ∧
    (1+t)*dpVisits t = 2 ∧ 0 < dpVisits t := by
  have a : 0 < 1+t := by grind
  have k : (1+t)*dpVisits t = 2 := by
    rw [Rat.mul_comm, dpVisits, Rat.div_mul_cancel]
    grind only
  have z : 0 ≤ dpVisits t := by
    apply Rat.le_of_mul_le_mul_left _ a
    grind only
  have b : 0 < dpVisits t :=
    Rat.lt_of_le_of_ne z (by intro e; rw [← e] at k; grind)
  refine ⟨⟨?_, dpPointLaw false, ?_⟩, k, b⟩
  · exact dpWeights _ _ z (Rat.mul_nonneg l z)
  intro f
  let x := dpVisits t
  change x*f false + t*x*f true =
    f false + 1/2*(x*((1-t)*f false + t*f true) +
      t*x*f true)
  have m : (1+t)*x*f false = 2*f false := by rw [k]
  grind only

/-!
## Solving at the destination first

The trap has a simple evaluation because every visit leads back to the same state. Its cost is paid immediately on arrival there and again on subsequent visits. At H the first charge is delayed at least one step. This difference in timing supplies the factor of a half in the home equation.
-/

def dpDeployment (t L : Rat) : DpTable Bool :=
  fun s => if s then -2*L else dpVisits t * (1-t*L)

/-!
**Theorem 29.4 · The candidate value.** The new policy has evaluation −2L at T and z(1 − tL) at H.

**Proof.** At T the update adds −L to half of −2L. At H let the proposed number be y. Its update is 1 plus half of (1 − t)y − 2tL. Agreement with y is equivalent to (1 + t)y = 2(1 − tL). Multiply the identity for z in Proposition 29.3 by 1 − tL to obtain exactly this equation.
-/

theorem dpDeployed (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpEval (dpDepot t L l h) dpNew (dpDeployment t L) := by
  intro s
  cases s
  · let y := dpVisits t * (1 - t*L)
    have k : (1+t)*y = 2*(1-t*L) := by
      unfold y
      rw [← Rat.mul_assoc, (dpCandidate t L l h).2.1]
    change 1 + 1/2*((1-t)*y + t*(-2*L)) = y
    grind only
  change -L + 1/2*(-2*L) = -2*L
  grind only


/-!
# 30. The price of a rare move

Consider a performance report for the two-depot model. It uses the exact new advantage at every state and the exact old occupancy. There is no uncertainty about the old policy's value and no error in the model of the new route. The report still assigns the same positive number to deployments with radically different consequences. Which part of the calculation is responsible?

## Two ways of reading the same advantage

Let G be the gain in initial value from H, with the zero value of the incumbent subtracted. Let U be the surrogate obtained by using the old occupancy to read the new policy's advantages relative to that same zero table. All quantities refer to the continuing policies. The surrogate is unnormalized, so U and G are both in units of total value.
-/

def dpProxy (M : DpModel Bool Bool) :=
  dpPast (dpRes M dpNew (fun _ => 0))

def dpGain (t L : Rat) := dpHome (dpDeployment t L) -
  dpHome (fun _ => 0)

/-!
**Proposition 30.1 · The missing charge.** In the two-depot model, U = 2 and G = z(1 − tL). Reading the very same advantage under the candidate occupancy gives G.

**Proof.** With zero continuation, the candidate advantage at H is 1 and the old occupancy puts weight 2 there. The candidate evaluation at H gives the expression for G by subtraction. The performance difference theorem applied with the candidate occupancy identifies its reading of the advantages with this gain.
-/

theorem dpAudit (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    let N := dpDepot t L l h
    dpProxy N = 2 ∧
    dpGain t L = dpVisits t * (1-t*L) ∧
    dpFuture t (dpRes N dpNew (fun _ => 0)) = dpGain t L := by
  refine ⟨?_, ?_, ?_⟩
  · change 2*(1 + 1/2*((1-t)*0 + t*0) - 0) = (2 : Rat)
    grind only
  · change dpVisits t * (1-t*L) - 0 = _
    grind only
  exact (dpPerformance (dpIncumbent t L l h).1
    (dpDeployed t L l h) (dpCandidate t L l h).1).symm

/-!
## A decision boundary

At fixed t, the consequences depend on both the probability of visiting the trap and the liability paid there. When considering a new task for a robot, a team might vary t by route selection and L by insurance or repair procedures. The boundary below tells the team which combination matters for the sign of the change.

**Exercise 30.2 · Three regimes.** Prove that G is positive when tL < 1, zero when tL = 1 and negative when tL > 1.

**Solution.** Substitute the gain formula from Proposition 30.1. The factor z is strictly positive by Proposition 29.3. The second factor is respectively positive, zero or negative, which fixes the sign of the product.
-/

theorem dpRegimes (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    (t*L < 1 → 0 < dpGain t L) ∧
    (t*L = 1 → dpGain t L = 0) ∧
    (1 < t*L → dpGain t L < 0) := by
  rw [(dpAudit t L l h).2.1]
  have z := (dpCandidate t L l h).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact Rat.mul_pos z (by grind)
  · intro a
    rw [a]
    grind only
  intro a
  have k := Rat.mul_lt_mul_of_pos_left
    (show 1 - t*L < 0 by grind) z
  grind only

/-!
## Testing a concrete proposal

The old policy never reaches T. It is tempting to reason that T should carry little weight because the proposed route also leads there infrequently. Take one chance in eight per visit to H and a charge of sixteen units at each visit to T. A small mass is multiplied by a substantial loss. The calculation is a useful check on the time at which a simulator posts a reward.

**Exercise 30.3 · One chance in eight.** For t = 1/8 and L = 16, compute the two candidate occupancy weights, the surrogate and the true gain. Compute also the overstatement U − G.

**Solution.** The home weight is 2 divided by 9/8, giving 16/9. The trap has an eighth of that weight, or 2/9. Reading the candidate advantages with these weights gives 16/9 minus sixteen times 2/9, which is −16/9. The surrogate reads only the home bonus and reports 2. Subtraction gives an overstatement of 34/9.
-/

theorem dpEighth :
    let t : Rat := 1/8
    let N := dpDepot t 16 (by grind) (by grind)
    dpVisits t = 16/9 ∧ t*dpVisits t = 2/9 ∧
    dpProxy N = 2 ∧ dpGain t 16 = -16/9 ∧
    dpProxy N - dpGain t 16 = 34/9 := by
  let t : Rat := 1/8
  have l : 0 ≤ t := by unfold t; grind
  have h : t ≤ 1 := by unfold t; grind
  have k := (dpCandidate t 16 l h).2.1
  have a := (dpAudit t 16 l h).1
  have b := (dpAudit t 16 l h).2.1
  unfold t at k a b
  grind only

/-!
## A family with the same favorable report

A single failure leaves open the possibility of a fixed safety margin. Perhaps a large enough reserve against an unobserved trap would make the surrogate trustworthy for all sufficiently small positive probabilities. The last theorem asks a sharper question. Hold even the transition probability fixed and let the liability vary.

The construction deliberately allows unbounded penalties across different problems. This assumption determines the reach of the conclusion. A common bound on the magnitude of all rewards or an enforced restriction on behavior outside the old support would change the problem. Neither restriction follows from the frequency of visits in the old log.

At t = 0 the trap has no weight under either policy, so its charge cannot be used to prescribe a loss. For a positive t the liability can trade off against the small chance of incurring it. In the following statement B measures the loss relative to the incumbent, which differs from the error in the favorable report by the bonus it advertises.

**Theorem 30.4 · Any prescribed shortfall.** Fix a rational probability 0 < t ≤ 1. For every rational B ≥ 0 there exists a nonnegative rational charge L for which the old-occupancy surrogate equals 2 while the true gain is exactly −B.

**Proof.** Choose L by dividing 1 + (1 + t)B/2 by t. Its numerator is at least one and its denominator is positive. Then 1 − tL equals −(1 + t)B/2. Multiplication by z gives −B since (1 + t)z = 2. The surrogate stays at 2 by Proposition 30.1. Thus one can prescribe the shortfall before choosing the penalty, even for a route that enters the trap very rarely.
-/

theorem dpShortfall (t B : Rat) (a : 0 < t) (h : t ≤ 1)
    (b : 0 ≤ B) :
    ∃ L, 0 ≤ L ∧
      dpProxy (dpDepot t L (by grind) h) = 2 ∧
      dpGain t L = -B := by
  let L := (1 + (1+t)*B/2)/t
  have l : 0 ≤ t := by grind
  have k : t*L = 1 + (1+t)*B/2 := by
    rw [Rat.mul_comm, Rat.div_mul_cancel]
    grind only
  have c : 0 ≤ L := by
    apply Rat.le_of_mul_le_mul_left _ a
    have m := Rat.mul_nonneg (show 0 ≤ 1+t by grind) b
    grind only
  have j := dpAudit t L l h
  refine ⟨L, c, j.1, ?_⟩
  rw [j.2.1, k]
  have m : (1+t)*dpVisits t*B = 2*B := by
    rw [(dpCandidate t L l h).2.1]
  grind only

end

/-!
# 31. Returns with an unfinished tail

A robot carries a parcel through a warehouse. We know its reward on each of the last twelve moves. At the thirteenth doorway the recording stops. An estimate of future reward is available at that doorway. Should a learner discard the recording, treat the doorway as an exit, or add the estimate to the observed rewards?

**Figure 31 · Attach the last estimate.** The predictions are two, four and eight. The arrows show rewards along the two recorded transitions.

This part of the book asks what a recorded path can establish. For the moment all the entries are fixed rational numbers. Later we will put a probability law on particular collections of records. Keeping these steps separate makes it possible to ask which conclusions survive an adversarial choice of what to record.

## Where the bootstrap enters

Each row contains the immediate reward r, the prediction v at the next state, and a feature w at the current state. The feature can flag visits to a state of interest. The return G of a list takes a discount g and a continuation t. On an empty list it is t. On a nonempty list it is the first reward plus g times the return of the remaining rows. The intermediate predictions and features play no part in this calculation.

A complete episode with zero terminal value uses t equal to zero. Using a learned continuation at an artificial stopping point is called bootstrapping. In either case the recursive definition gives the same interface for a single row and for a long recording.
-/

structure TdRow where
  r : Rat
  v : Rat
  w : Rat

def tdReturn (g t : Rat) : List TdRow → Rat
  | [] => t
  | x :: xs => x.r + g * tdReturn g t xs

/-!
**Theorem 31.1 · Joining recordings.** The return of a prefix followed by a suffix equals the return of the prefix with continuation equal to the return of the suffix, using the same discount throughout.

**Proof.** Induct on the prefix. An empty prefix returns its continuation. Removing a first row exposes the shorter concatenation. Replace its return by the induction formula and apply the same affine map, reward plus discounted input, on both sides.
-/

theorem tdSplice (g t : Rat) (p s : List TdRow) :
    tdReturn g t (p ++ s) =
      tdReturn g (tdReturn g t s) p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,tdReturn,ih]

/-!
## Sensitivity to the boundary

Suppose two teams agree on the observed rewards but attach different estimates to the unobserved tail. To compare their calculations we only need the number of rows and the discount. The next identity remains algebraically valid even when g lies outside the usual discount range.

**Proposition 31.2 · Boundary error.** For continuations a and b the difference of the returns on a recording of length n is g to the power n times a minus b in parentheses.

**Proof.** At length zero the coefficient is one. On removing the first row the two copies of its reward cancel. Multiplying the remaining difference by g increases the exponent in the induction formula by one.
-/

theorem tdBoundary (g a b : Rat) (xs : List TdRow) :
    tdReturn g a xs - tdReturn g b xs =
      g ^ xs.length * (a-b) := by
  induction xs with
  | nil => simp [tdReturn,Rat.pow_zero]
  | cons x xs ih =>
    simp only [tdReturn,List.length_cons,Rat.pow_succ]
    rw [show x.r + g * tdReturn g a xs -
         (x.r + g * tdReturn g b xs) =
           g * (tdReturn g a xs - tdReturn g b xs)
        from by grind,ih]
    grind

/-!
**Exercise 31.3 · Recover the continuation.** Suppose g is positive and two returns on the same list agree. Prove that the continuations agree, even for an empty list.

**Solution.** Every power of g is positive by induction, beginning with one and multiplying by a positive factor at every step. The boundary formula now says a positive number times the difference is zero. Compare both orders of the difference with zero after scaling by that number and cancel the positive factor.
-/

theorem tdRecover (g a b : Rat) (xs : List TdRow)
    (p : 0 < g)
    (h : tdReturn g a xs = tdReturn g b xs) :
    a = b := by
  have pos (n : Nat) : 0 < g ^ n := by
    induction n with
    | zero => rw [Rat.pow_zero]; decide
    | succ n ih =>
      rw [Rat.pow_succ]
      exact Rat.mul_pos ih p
  have e := tdBoundary g a b xs
  have z : g ^ xs.length * (a-b) = 0 := by grind
  have l : a-b ≤ 0 :=
    Rat.le_of_mul_le_mul_left (by rw [z,Rat.mul_zero]; decide)
      (pos xs.length)
  have r : 0 ≤ a-b :=
    Rat.le_of_mul_le_mul_left (by rw [z,Rat.mul_zero]; decide)
      (pos xs.length)
  grind

/-!
## A record for later experiments

In the following two moves the learner collects one unit on entering the passage and pays two on leaving it. The predictions at the intermediate state and the doorway are four and eight. Both moves have feature one. Think of the feature as a coarse label for a region containing the two starting positions.
-/

def tdHall : List TdRow := [⟨1,4,1⟩,⟨-2,8,1⟩]

/-!
**Exercise 31.4 · A false exit.** Evaluate the return of the passage at discount one half, first closing the record with zero and then continuing at eight. Verify that the difference agrees with two discount factors.

**Solution.** The second row contributes minus two when closed and two when continued. The first reward then gives zero and two respectively. The change equals eight times one quarter. The calculation measures sensitivity to the chosen boundary without deciding which boundary describes the warehouse.
-/

theorem tdDoor :
    tdReturn (1/2) 0 tdHall = 0 ∧
    tdReturn (1/2) 8 tdHall = 2 ∧
    (2 : Rat) = (1/2)^2 * 8 := by
  decide +kernel

/-!
# 32. Telescoping the prediction errors

The passage has a return of two at the learned boundary. A learner predicting two at the entrance could nevertheless receive a positive correction after its first move. To understand this apparent discrepancy, record the surprise at every move and ask how the surprises combine.

Let u denote the prediction at the current state. The temporal difference error, abbreviated TD error, is the one-step target r + g v less u. The next row begins at prediction v. For this calculation we pass a prediction from one row to the next unchanged. A table that is updated during the walk may violate that convention.

## The last available prediction

Define the endpoint of a recording with initial prediction u to be the final next-state prediction, or u for an empty recording. Define the discounted error total recursively by adding the current TD error to g times the remaining total. The same formula will be useful later with a separate discount for errors.
-/

def tdEnd : Rat → List TdRow → Rat
  | u, [] => u
  | _, x :: xs => tdEnd x.v xs

def tdDelta (g u : Rat) (x : TdRow) :=
  x.r + g * x.v - u

def tdErrors (g d : Rat) : Rat → List TdRow → Rat
  | _, [] => 0
  | u, x :: xs =>
    tdDelta g u x + d * tdErrors g d x.v xs

/-!
**Exercise 32.1 · Carrying the endpoint.** Prove that the endpoint after two consecutive lists is obtained by using the endpoint after the first as the starting prediction for the second.

**Solution.** Induct on the first list with arbitrary starting prediction. The empty case returns that prediction. With a first row, both computations discard the old starting prediction and use the next value from that row. Apply induction at this new starting prediction.
-/

theorem tdEndAppend (u : Rat) (p s : List TdRow) :
    tdEnd u (p ++ s) = tdEnd (tdEnd u p) s := by
  induction p generalizing u with
  | nil => rfl
  | cons x xs ih => exact ih x.v

/-!
**Theorem 32.2 · The path identity.** Discounting the TD errors by the same g used for rewards gives the return continued at the endpoint minus the initial prediction.

**Proof.** An empty record contributes zero, which is also the difference between its endpoint and its starting prediction. At a first row the error includes g times the next prediction. By induction the remaining discounted sum contributes the negative of that term and g times the return on the tail. Cancellation gives the required difference.
-/

theorem tdTelescope (g u : Rat) (xs : List TdRow) :
    tdErrors g g u xs =
      tdReturn g (tdEnd u xs) xs - u := by
  induction xs generalizing u with
  | nil => simp only [tdErrors,tdEnd,tdReturn]; grind
  | cons x xs ih =>
    rw [tdErrors,ih,tdEnd,tdReturn]
    unfold tdDelta
    grind

/-!
## Moving the stopping point

A data system may cut a long walk into files. If the listener knows the length, the first prediction, the last prediction and the error total of each file, it can combine files whenever the supplied predictions agree across the cut. A change of discount for the errors alone will still permit composition.

**Proposition 32.3 · Splitting a total.** For any error discount d, a prefix of length n contributes its own error total plus d to the power n times the suffix total started at the prefix endpoint.

**Proof.** For an empty prefix the multiplier is one. For a nonempty prefix expand the first error, apply induction to the remaining prefix from the new prediction, and distribute d. The suffix acquires one extra factor d and the prefix total regains its first error.
-/

theorem tdSplit (g d u : Rat) (p s : List TdRow) :
    tdErrors g d u (p ++ s) = tdErrors g d u p +
      d ^ p.length * tdErrors g d (tdEnd u p) s := by
  induction p generalizing u with
  | nil => simp [tdErrors,tdEnd,Rat.pow_zero,Rat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append,tdErrors,ih,tdErrors,tdEnd,
      List.length_cons,Rat.pow_succ]
    grind

/-!
## What a single correction can hide

An accurate entrance prediction need not imply accuracy at the intermediate state. Conversely a small first error tells us little about the unobserved remainder. We can exhibit complete cancellation with a record already in hand.

**Exercise 32.4 · The entrance prediction.** Start the passage at prediction two and discount one half. Verify that the successive errors are one and minus two, and their discounted sum vanishes.

**Solution.** The first target is one plus half of four, exceeding two by one. The second is minus two plus half of eight, falling short of four by two. The latter shortfall carries weight one half. The two contributions cancel, exactly as the path identity predicts from the entrance and endpoint data.
-/

theorem tdCancel :
    tdDelta (1/2) 2 ⟨1,4,1⟩ = 1 ∧
    tdDelta (1/2) 4 ⟨-2,8,1⟩ = -2 ∧
    tdErrors (1/2) (1/2) 2 tdHall = 0 := by
  decide +kernel

/-!
# 33. A mixture of stopping horizons

One-step learning trusts the prediction immediately after the move. Full-return learning uses the prediction at the end of the record. To interpolate, imagine tossing a coin after every move for which another move is available. Continue with probability l and stop with probability 1 minus l. On stopping, attach the current prediction to the rewards already collected. At the boundary use the endpoint. No further coin toss is necessary.

This experiment defines the finite lambda return. To see the distinction from simply changing the discount, notice that an early stop pays a learned continuation. It can give a positive target even on a path containing only zero rewards.

## A finite experiment on return values

For any rational payoff function f we compute the weighted total of f of the stopped return. An empty walk presents f with the starting prediction. For a first move, put that reward and discount into f before passing it on to the continuing branch. This arrangement avoids having to index every possible stopping horizon explicitly.

The totals have a probability interpretation when l lies between zero and one. The identities below are algebraic, and the proof checker allows any rational l. The lambda target itself uses the identity payoff.
-/

def tdStop (g l : Rat) :
    Rat → List TdRow → (Rat → Rat) → Rat
  | u, [], f => f u
  | _, x :: xs, f =>
    (1-l) * f (x.r + g*x.v) +
      l * tdStop g l x.v xs (fun z => f (x.r + g*z))

def tdLambda (g l u : Rat) (xs : List TdRow) : Rat :=
  tdStop g l u xs (fun z => z)

/-!
**Exercise 33.1 · All the mass.** Show that the total for a constant payoff c is c on every recording, including the empty recording.

**Solution.** With no move the sole value is c. Passing a constant function to a continuing branch preserves constancy. Induction gives c there too. The two branch coefficients sum to one, so the combined payoff is c.
-/

theorem tdMass (g l u c : Rat) (xs : List TdRow) :
    tdStop g l u xs (fun _ => c) = c := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [tdStop,ih]
    grind

/-!
**Lemma 33.2 · Affine payoffs.** Applying the affine map z ↦ a + b z to a payoff f before taking its total gives a plus b times the original total.

**Proof.** On an empty path the identity holds by evaluation. At the first row apply the induction hypothesis to the payoff obtained by inserting the first reward and discount inside f. The two constant terms combine to a. The rest of the expression is b times the recursion for the original payoff.
-/

theorem tdAffine (g l u a b : Rat) (xs : List TdRow)
    (f : Rat → Rat) :
    tdStop g l u xs (fun z => a + b*f z) =
      a + b * tdStop g l u xs f := by
  induction xs generalizing u f with
  | nil => rfl
  | cons x xs ih =>
    simp only [tdStop]
    rw [ih x.v (fun z => f (x.r + g*z))]
    grind

/-!
## A different discount for surprises

The reward discount g is a property of the chosen task. The coin parameter l changes which information enters the target. Their product has a third interpretation. It tells us the weight attached to each additional step of prediction error.

**Theorem 33.3 · Lambda correction.** Subtracting the starting prediction from the lambda target gives the sum of TD errors calculated with reward discount g and error discount g l.

**Proof.** Use induction on the record. Both corrections at an empty list are zero. For the continuing branch, the affine payoff lemma moves the first reward and discount outside the total on the suffix. Subtract the current prediction and collect one copy of the first TD error. What remains is g l times the difference between the suffix target and its initial prediction. Apply induction.
-/

theorem tdLambdaErrors (g l u : Rat) (xs : List TdRow) :
    tdLambda g l u xs - u = tdErrors g (g*l) u xs := by
  unfold tdLambda
  induction xs generalizing u with
  | nil => simp only [tdStop,tdErrors]; grind
  | cons x xs ih =>
    rw [tdStop,tdErrors,← ih x.v]
    have e := tdAffine g l x.v x.r g xs (fun z => z)
    unfold tdDelta
    grind

/-!
For a nonempty list the one-step target is the first reward plus the discounted prediction at its destination. The longest target is the complete return on that list continued at the endpoint. The error description gives a short verification of both limiting choices without any limiting process.

**Exercise 33.4 · Endpoints of the mixture.** On a nonempty recording show that l equal to zero gives the one-step target and l equal to one gives the longest target.

**Solution.** With l zero the stopping recursion keeps only its first payoff. With l one the error discount equals the reward discount. Apply the preceding result and telescope the resulting total. Add back the starting prediction.
-/

theorem tdEndpoints (g u : Rat) (x : TdRow)
    (xs : List TdRow) :
    tdLambda g 0 u (x::xs) = x.r + g*x.v ∧
    tdLambda g 1 u (x::xs) =
      tdReturn g (tdEnd u (x::xs)) (x::xs) := by
  constructor
  · rw [tdLambda,tdStop]
    grind
  · have e := tdLambdaErrors g 1 u (x::xs)
    rw [Rat.mul_one,tdTelescope] at e
    grind

/-!
# 34. Eligibility and the backward view

Computing a fresh lambda return for every starting position revisits the same suffixes many times. Suppose the desired correction to one coefficient is the sum of these prediction errors, each multiplied by the feature at its starting position. Can we compute the entire correction using only the current row and two scalars carried from the past?

**Figure 34 · Two traces.** Each step adds a feature of size one. The trace at the second step also carries a quarter of the first feature.

The trick is to change the order of the charges. In the forward view, choose a starting position and look ahead for its errors. In the backward view, read a new error and look back at the starting positions to which it contributes. Each step into the past adds a factor g l. An eligibility trace is the weighted sum of the features of these past positions.

## Two passes that count different objects

The forward total below uses a lambda target at every position. The backward total carries a trace z from just before the current row. Replace it by w + g l z before charging the new error. Each recursion also carries the prediction assigned by the preceding row. Neither recursion changes any of the predictions in the file.
-/

def tdFront (g l : Rat) : Rat → List TdRow → Rat
  | _, [] => 0
  | u, x :: xs =>
    x.w * (tdLambda g l u (x::xs) - u) +
      tdFront g l x.v xs

def tdBack (g l : Rat) : Rat → Rat → List TdRow → Rat
  | _, _, [] => 0
  | z, u, x :: xs =>
    let y := x.w + g*l*z
    y * tdDelta g u x + tdBack g l y x.v xs

/-!
**Theorem 34.1 · The incoming trace.** The backward total from trace z equals the forward total plus g l z times the discounted error sum with error discount g l.

**Proof.** Induct on the record, leaving both incoming quantities free. On an empty record all totals vanish. For a first row let y be its new trace. By induction the backward suffix contributes the forward suffix and g l y times its error sum. Including the current charge gives y times the error sum from this position plus the forward suffix. Split y into the current feature and the incoming part. The lambda correction identity turns the current feature contribution into the first forward term.
-/

theorem tdIncoming (g l z u : Rat) (xs : List TdRow) :
    tdBack g l z u xs = tdFront g l u xs +
      g*l*z * tdErrors g (g*l) u xs := by
  induction xs generalizing z u with
  | nil => simp only [tdFront,tdBack,tdErrors]; grind
  | cons x xs ih =>
    simp only [tdBack,ih,tdFront,tdLambdaErrors,tdErrors]
    grind

/-!
**Corollary 34.2 · A single scan.** The backward total with initial trace zero equals the forward total on every recording.

**Proof.** The initial-trace term in the preceding formula vanishes. The remaining equality uses precisely the two procedures applied to the same recorded predictions.
-/

theorem tdForwardBackward (g l u : Rat)
    (xs : List TdRow) :
    tdBack g l 0 u xs = tdFront g l u xs := by
  rw [tdIncoming]
  grind

/-!
## Testing a trace implementation

The passage has two unit features. At discount one half and continuation probability one half, the second trace should include a quarter of the first feature. An implementation that resets the trace on visiting the same feature again would lose the quarter carried forward from the first step, breaking the agreement of the two calculations.

**Exercise 34.3 · Two visits.** On the passage, start at prediction two and set g and l to one half. Compute the lambda target at the entrance and both total corrections starting with zero trace. Verify that the target is five halves and both totals are minus three halves.

**Solution.** The entrance target is halfway between three and two. This contributes one half at the entrance, while the second correction contributes minus two. In the backward view the traces are one and five quarters. Multiply by the successive errors one and minus two to recover the same total.
-/

theorem tdVisits :
    tdLambda (1/2) (1/2) 2 tdHall = 5/2 ∧
    tdFront (1/2) (1/2) 2 tdHall = -3/2 ∧
    tdBack (1/2) (1/2) 0 2 tdHall = -3/2 := by
  decide +kernel

/-!
## What must cross a file boundary

Imagine keeping the most recent prediction but losing the trace on a system restart. The theorem with incoming trace gives a correction for the rest of the recording. To use it we need the lost trace and a way to evaluate the discounted error total on the suffix. Two different hypotheses for the lost trace can therefore be compared without reprocessing the earlier rows.

**Exercise 34.4 · A restart audit.** Compare backward totals with incoming traces p and q, all other inputs fixed. Show that their difference is g l times p minus q in parentheses times the discounted error sum on the available recording.

**Solution.** Apply the incoming-trace identity twice. The forward total depends only on the available rows and initial prediction and cancels on subtraction. Factoring the shared error sum leaves the claimed trace difference.
-/

theorem tdRestart (g l p q u : Rat)
    (xs : List TdRow) :
    tdBack g l p u xs - tdBack g l q u xs =
      g*l*(p-q) * tdErrors g (g*l) u xs := by
  rw [tdIncoming,tdIncoming]
  grind

/-!
# 35. When the table moves

The equality of two ways to process a file is easy to misapply. Suppose a learner writes a new prediction immediately after each row. Recalculating the next error with that prediction changes the file itself. To isolate the effect, consider one state with one action leading back to itself. Only the rewards vary.

**Figure 35 · Overshoot.** Gain three reverses the sign and doubles the magnitude in the zero-target experiment. The horizontal axis marks zero.

Let q be the value of the cell before an update, a the step size and g the discount. The error for reward r is r + g q − q. Add a times this error to q. We will compare two procedures. One reads the same old q on every row and adds all the proposed changes at the end. The other writes the cell before the next read. Both use one-step errors, the case of lambda zero.

## The linear part of an update

If two copies of a learner see the same rewards, the dependence of their final discrepancy on the initial discrepancy is especially simple. Write k for 1 − a(1 − g). For ordinary discounts and step sizes this factor is often close to one. A learner can therefore retain information about its initialization across many observations.
-/

def tdCell (g a q r : Rat) := q + a*(r + g*q - q)

def tdMoving (g a : Rat) : Rat → List Rat → Rat
  | q, [] => q
  | q, r :: rs => tdMoving g a (tdCell g a q r) rs

def tdFixed (g a q : Rat) : List Rat → Rat
  | [] => q
  | r :: rs => a*(r + g*q - q) + tdFixed g a q rs

/-!
**Theorem 35.1 · Dependence on initialization.** For a list of n rewards the moving learner started at p ends above the one started at q by the signed amount k to the power n times the initial difference p minus q.

**Proof.** Induct on the reward list with both initial predictions arbitrary. The empty list has factor one. In the first update the contributions of the common reward cancel, leaving k times the incoming difference. Apply the induction formula to the two new predictions on the shorter list and combine the powers.
-/

theorem tdCellMemory (g a p q : Rat) (rs : List Rat) :
    tdMoving g a p rs - tdMoving g a q rs =
      (1-a*(1-g)) ^ rs.length * (p-q) := by
  induction rs generalizing p q with
  | nil => simp [tdMoving,Rat.pow_zero]
  | cons r rs ih =>
    simp only [tdMoving,List.length_cons,Rat.pow_succ]
    rw [ih]
    unfold tdCell
    grind

/-!
## Measuring the feedback within a pair

In the frozen procedure both proposed changes are linear in the step size. When the second read sees the first write, a further factor of the step size enters through the prediction. This suggests looking at the term of degree two before looking at more complicated records.

**Proposition 35.2 · The first correction to freezing.** On two rewards r and s the moving result less the frozen result equals a²(g − 1) times the first TD error.

**Proof.** The second error differs between the procedures by g minus one times the change in the first prediction. That change equals a times the first error. The second update scales the difference by another a. The increments for the first reward itself agree and cancel.
-/

theorem tdSecondOrder (g a q r s : Rat) :
    tdMoving g a q [r,s] - tdFixed g a q [r,s] =
      a^2 * (g-1) * (r + g*q - q) := by
  simp only [tdMoving,tdCell,tdFixed]
  grind

/-!
The dependence on the first reward leads to a direct diagnostic. Reverse the order of two observed rewards and repeat the computation from the same initialization. Whenever the two answers differ, the difference cannot come from merely adding the same two stored increments in a different order in exact arithmetic.

**Exercise 35.3 · An order effect.** Prove that the frozen predictions agree under this reversal. Show that the moving result in order r,s less the moving result in order s,r equals a²(g − 1)(r − s).

**Solution.** Expanding the frozen rule shows two contributions added to the same q, so exchange their order. Subtract the two second-order identities. The frozen terms now cancel, as does the initial prediction contribution inside the first error. Only the reward difference remains.
-/

theorem tdSwap (g a q r s : Rat) :
    tdFixed g a q [r,s] = tdFixed g a q [s,r] ∧
    tdMoving g a q [r,s] - tdMoving g a q [s,r] =
      a^2 * (g-1) * (r-s) := by
  have h : tdFixed g a q [r,s] = tdFixed g a q [s,r] := by
    simp only [tdFixed]
    grind
  have f := tdSecondOrder g a q r s
  have b := tdSecondOrder g a q s r
  exact ⟨h,by grind⟩

/-!
## A large step

The formula for memory permits a different stress test. With zero reward and zero discount the learner takes a step towards zero. Excessive gain can carry it across the target and further away than it was before the observation.

**Exercise 35.4 · Oscillation with growth.** Start at one. Set a to three and g to zero. For every n prove that n successive zero rewards produce the prediction minus two raised to n.

**Solution.** Compare with a second copy initialized to zero. That copy remains zero by induction because each error is zero. The memory factor of the first copy is minus two. Use the length of the repeated list and the initial difference one.
-/

theorem tdUnstable (n : Nat) :
    tdMoving 0 3 1 (List.replicate n 0) =
      (-2 : Rat) ^ n := by
  have h : tdMoving 0 3 0 (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,tdMoving]
      rw [show tdCell 0 3 0 0 = 0 from by decide +kernel]
      exact ih
  have e := tdCellMemory 0 3 1 0 (List.replicate n 0)
  rw [List.length_replicate,h,
    show (1-3*(1-0) : Rat) = -2 from by decide +kernel] at e
  grind

/-!
# 36. The memory of a step size

Imagine collecting complete episodes, all starting at the same cell, and using their returns as Monte Carlo targets. Some episodes are recent. Some took place before the last warehouse reconfiguration. The learner now has to decide how much of the old estimate to keep after each observation.

For a target y and a step size a write M(a,q,y) for the blend of the old estimate q and the target, with coefficients 1 − a and a. We allow the target and step size to be logged together. In particular they can depend on one another. Once the log is fixed, we can ask exactly how every observation contributes to the final estimate.

## A record of gains and targets

Each pair gives a step size first and a target second. Denote by P the product of the retained fractions, with product one for an empty record. A payment from a row reaches the end only after multiplication by the retention of all later rows. Define W by that payment rule, allowing the target column to be transformed by a function f before the calculation.
-/

def tdMix (a q y : Rat) := (1-a)*q + a*y

abbrev TdLog := List (Rat × Rat)

def tdRead : Rat → TdLog → Rat
  | q, [] => q
  | q, z :: zs => tdRead (tdMix z.1 q z.2) zs

def tdRetain : TdLog → Rat
  | [] => 1
  | z :: zs => (1-z.1) * tdRetain zs

def tdPaid (f : Rat → Rat) : TdLog → Rat
  | [] => 0
  | z :: zs => z.1 * tdRetain zs * f z.2 + tdPaid f zs

/-!
**Theorem 36.1 · Exact attribution.** The final estimate from q equals P times q plus W applied to the identity function.

**Proof.** The empty record pays nothing and retains the entire initial value. For a first row use induction on the suffix starting with the blended estimate. Distribute the suffix retention. Its product with the retained part of q is the initial-value term for the full log. Its product with the new contribution is the first payment of W.
-/

theorem tdAttribution (q : Rat) (zs : TdLog) :
    tdRead q zs =
      tdRetain zs * q + tdPaid (fun y => y) zs := by
  induction zs generalizing q with
  | nil => simp [tdRead,tdRetain,tdPaid,Rat.add_zero]
  | cons z zs ih =>
    rw [tdRead,ih,tdRetain,tdPaid]
    unfold tdMix
    grind

/-!
**Exercise 36.2 · The missing mass.** Replace each target in the payment rule by one. Show that the resulting payments sum to 1 − P, where P is the retention.

**Solution.** Begin with zero at the empty list. For a new first row add its gain times the suffix retention to one minus the suffix retention. Factoring the latter retention gives one minus the retention for the entire record.
-/

theorem tdPayments (zs : TdLog) :
    tdPaid (fun _ => 1) zs = 1 - tdRetain zs := by
  induction zs with
  | nil => simp only [tdPaid,tdRetain]; grind
  | cons z zs ih =>
    rw [tdPaid,ih,tdRetain]
    grind

/-!
## Counting complete observations

A gain of one on the first observation discards the initialization. On the next observation the arithmetic mean requires a gain of one half, then one third, and so on. One can audit this schedule with an accounting identity. If the old count is n, the new gain must satisfy (n + 1)a = 1. This form avoids dividing by an old count that could be zero.

**Proposition 36.3 · One more observation.** For rational n and gain a satisfying the accounting identity, the new count n + 1 times M(a,q,y) equals n q plus y. In particular the formula includes the first update from an arbitrary estimate.

**Proof.** Expand the blend. The coefficient of y in the scaled result equals one by hypothesis. The coefficient of q is the new count minus this same unit, giving n. No separate initialization argument is required.
-/

theorem tdMeanStep (n a q y : Rat) (h : (n+1)*a = 1) :
    (n+1) * tdMix a q y = n*q + y := by
  unfold tdMix
  grind

/-!
The identity for one more observation is a local test. The next exercise shows how a local check with an updated count certifies an entire sequence. For convenience the count and total of the log are evaluated in rational arithmetic. The count adds a unit per row, and the total ignores the gains.
-/

def tdSchedule : Rat → TdLog → Prop
  | _, [] => True
  | n, z :: zs =>
    (n+1)*z.1 = 1 ∧ tdSchedule (n+1) zs

def tdCount : TdLog → Rat
  | [] => 0
  | _ :: zs => 1 + tdCount zs

def tdTotal : TdLog → Rat
  | [] => 0
  | z :: zs => z.2 + tdTotal zs

/-!
**Exercise 36.4 · The full schedule.** For a log passing the schedule test from count n, prove that the final count times the final estimate equals n q plus the total of the targets.

**Solution.** Induct on the log. In the nonempty case the suffix starts at count n + 1 with the blended estimate. Reassociate the final count accordingly. Use induction and replace the initial contribution for the suffix by the one-observation formula. This adds the first target to precisely the total of the suffix.
-/

theorem tdMean (n q : Rat) (zs : TdLog)
    (h : tdSchedule n zs) :
    (n + tdCount zs) * tdRead q zs =
      n*q + tdTotal zs := by
  induction zs generalizing n q with
  | nil => simp only [tdRead,tdCount,tdTotal]; grind
  | cons z zs ih =>
    rw [tdSchedule] at h
    rw [tdCount,← Rat.add_assoc,tdRead,tdTotal,
      ih (n+1) _ h.2,tdMeanStep n z.1 q z.2 h.1]
    grind

/-!
# 37. Monte Carlo targets and noise

The arithmetic mean gives a precise answer to an accounting question. To discuss accuracy, we must also specify how the targets vary. Consider independent episodes whose returns have a common center m. In episode i the return is m plus or minus a fixed amplitude, each sign having probability one half. The amplitudes need not coincide.

Take a weighted estimate with fixed coefficients adding to one. After subtracting m, its error is a sum of signed numbers. Each number is the coefficient on an episode times the amplitude of that episode. An initial bias can be included as an extra shift d. We now study this signed error model directly. It illustrates why choosing the weights after inspecting the signs would require a separate analysis.

## A probability space built one sign at a time

Write E(d,ws,f) for the average payoff f of the shifted signed sum with weights ws. At every node split equally between adding and subtracting the next weight. All leaves have equal probability, including when some weights vanish and different leaves give the same error. The energy of a list is the sum of its squared weights.
-/

def tdSigns : Rat → List Rat → (Rat → Rat) → Rat
  | d, [], f => f d
  | d, w :: ws, f =>
    (tdSigns (d+w) ws f + tdSigns (d-w) ws f) / 2

def tdEnergy : List Rat → Rat
  | [] => 0
  | w :: ws => w*w + tdEnergy ws

/-!
**Theorem 37.1 · Exact squared error.** Averaging the square of the shifted signed sum gives the square of d plus the energy of the weights.

**Proof.** At an empty list the sole squared error is d squared. Suppose the first weight is w. By induction the two branch averages equal the common suffix energy plus the squares of d + w and d − w respectively. Their cross terms have opposite signs. The average retains d squared, w squared and one copy of the suffix energy.
-/

theorem tdMoment (d : Rat) (ws : List Rat) :
    tdSigns d ws (fun z => z*z) = d*d + tdEnergy ws := by
  induction ws generalizing d with
  | nil => simp [tdSigns,tdEnergy,Rat.add_zero]
  | cons w ws ih =>
    rw [tdSigns,ih,ih,tdEnergy]
    grind

/-!
**Exercise 37.2 · Equally weighted noise.** Let n be a natural number and w a rational number such that n w equals one. For the signed sum with n copies of w and no shift, prove that its mean square equals w.

**Solution.** First prove by induction that the energy of k copies is k times w squared. Adding one weight adds one square. For k equal to n, substitute in the moment formula and group n w into a factor of one. The condition excludes the empty sample.
-/

theorem tdEqualWeights (n : Nat) (w : Rat)
    (h : (n : Rat)*w = 1) :
    tdSigns 0 (List.replicate n w) (fun z => z*z) = w := by
  have u (k : Nat) :
      tdEnergy (List.replicate k w) = k*w*w := by
    induction k with
    | zero => simp [tdEnergy]
    | succ k ih =>
      rw [List.replicate_succ,tdEnergy,ih]
      grind
  rw [tdMoment,u,h]
  grind

/-!
## From a budget to a tail probability

For a threshold t, signal an alarm when the squared error reaches or exceeds t. Squaring before comparison includes both directions of error. The inclusiveness of this convention matters in a finite experiment since a large fraction of leaves may lie exactly on the boundary.
-/

def tdAlarm (t z : Rat) : Rat :=
  if t ≤ z*z then 1 else 0

/-!
**Theorem 37.3 · A finite tail bound.** The alarm probability multiplied by the threshold is at most d squared plus the energy. The bound holds for every rational threshold and gives an upper bound on probability by division when the threshold is positive.

**Proof.** At a leaf the alarm costs either t, which the square covers by definition, or zero, which every square covers. The latter nonnegativity follows by multiplying two copies of the magnitude. Each internal node averages its two branch bounds. The cross terms between the shift and the current weight cancel as in the moment calculation. Induct back to the root. For a positive threshold, dividing both sides by it preserves the order.
-/

theorem tdTail (d t : Rat) (ws : List Rat) :
    t * tdSigns d ws (tdAlarm t) ≤ d*d + tdEnergy ws ∧
    (0 < t → tdSigns d ws (tdAlarm t) ≤
      (d*d + tdEnergy ws)/t) := by
  have prod : t * tdSigns d ws (tdAlarm t) ≤
      d*d + tdEnergy ws := by
    induction ws generalizing d with
    | nil =>
      rw [tdSigns,tdEnergy,tdAlarm]
      have u : 0 ≤ d*d := by
        rcases (Rat.le_total : 0 ≤ d ∨ d ≤ 0) with h|h
        · exact Rat.mul_nonneg h h
        · have k : 0 ≤ -d := by grind
          have r := Rat.mul_nonneg k k
          grind
      split <;> grind
    | cons w ws ih =>
      rw [tdSigns,tdEnergy]
      have p := ih (d+w)
      have q := ih (d-w)
      grind
  refine ⟨prod, ?_⟩
  intro ht
  apply Rat.le_of_mul_le_mul_left _ ht
  rw [Rat.mul_comm t ((d*d + tdEnergy ws)/t),
    Rat.div_mul_cancel (show t ≠ 0 by grind)]
  exact prod

/-!
## Checking the boundary by enumeration

Three unit-amplitude episodes make a useful diagnostic because no sign sum vanishes. Two leaves have three equal signs. The remaining six contain one sign differing from the other two. In particular a threshold that treats equality incorrectly will change the measured alarm rate.

**Exercise 37.4 · Two resolutions.** With shift zero and three weights of one third, calculate the alarm probability at thresholds one and one ninth. Verify that the first probability is strictly smaller than the energy.

**Solution.** The two unanimous sign triples give squared error one. All other triples give one ninth. At the larger threshold two out of eight leaves ring the alarm. At the smaller threshold all eight do. The energy is one third, strictly larger than one quarter.
-/

theorem tdThreeSigns :
    let ws : List Rat := [1/3,1/3,1/3]
    tdSigns 0 ws (tdAlarm 1) = 1/4 ∧
    tdSigns 0 ws (tdAlarm (1/9)) = 1 ∧
    1/4 < tdEnergy ws := by
  decide +kernel

/-!
# 38. The price of taking a maximum

One state offers two actions of equal true value. Each action has an unbiased value estimate on a two-ticket experiment. Does looking up the larger of the two estimates give an unbiased estimate of the better action's value? This question concerns the target in control learning. Even a learner that will never execute the selected action can use the maximum as a continuation value in an earlier update.

**Figure 38 · Two noisy tickets.** Read the larger entry in each row. The mean of the selected entries exceeds the common column mean when h is positive.

Label the actions false and true. For two scores u and v choose true on a tie. The selected score is the larger value. We use this very small action type to keep tie handling and dependence between estimates visible throughout the rest of this part.

## A selection rule

The choice function returns an action. The score function picks its numerical entry. It will be useful to separate the act of choosing from the act of reading a score, because the second lookup might use a different pair of estimates.
-/

def tdChoose (u v : Rat) : Bool :=
  if u ≤ v then true else false

def tdPick (u v : Rat) (b : Bool) := if b then v else u

def tdBest (u v : Rat) := tdPick u v (tdChoose u v)

/-!
**Exercise 38.1 · Dominance.** For any two scores prove that the selected score dominates the score of either action. Also prove that it cannot exceed a common upper bound for the scores.

**Solution.** Compare u and v. When u is at most v the selection returns v, and when u exceeds v it returns u. For each comparison inspect the requested action to prove dominance. The selected score inherits its own upper bound in either case.
-/

theorem tdDominates (u v : Rat) :
    (∀ b, tdPick u v b ≤ tdBest u v) ∧
    (∀ c, u ≤ c → v ≤ c → tdBest u v ≤ c) := by
  unfold tdBest tdChoose
  split
  · constructor
    · intro b
      cases b <;> simp only [tdPick] <;> grind
    · exact fun _ _ h => h
  · constructor
    · intro b
      cases b <;> simp only [tdPick] <;> grind
    · exact fun _ h _ => h

/-!
## A comparison with a fixed action

Write the first ticket as the pair u,v and the second as p,q. A learner that can see the ticket before naming an action can always match the payoff of a learner forced to use the same action on both tickets. This comparison yields an inequality concerning estimates, without requiring either ticket to be a realistic model of environmental randomness.

**Theorem 38.2 · A two-ticket selection inequality.** The larger of the two mean scores is at most the mean of the two selected scores.

**Proof.** On each ticket bound the false score by that ticket's maximum and do the same for the true score. Average the two bounds separately by action. Both means are now bounded by the same number. Use the upper-bound part of the dominance exercise.
-/

theorem tdJensen (u v p q : Rat) :
    tdBest ((u+p)/2) ((v+q)/2) ≤
      (tdBest u v + tdBest p q)/2 := by
  have f : u ≤ tdBest u v := (tdDominates u v).1 false
  have t : v ≤ tdBest u v := (tdDominates u v).1 true
  have i : p ≤ tdBest p q := (tdDominates p q).1 false
  have j : q ≤ tdBest p q := (tdDominates p q).1 true
  exact (tdDominates _ _).2 _ (by grind) (by grind)

/-!
Now take errors of opposite signs on the two actions and swap their signs between tickets. For an action chosen before seeing a ticket these errors cancel. The maximizing choice can make the positive error survive on every ticket.

**Proposition 38.3 · Exact selection bias.** Given a common value m and amplitude h at least zero, the pairs (m+h,m−h) and (m−h,m+h) have action means m and m. The average of their maxima is m+h.

**Proof.** Each action sees the two opposite displacements exactly once. In either ticket the upper score is m+h by nonnegativity of h. At h zero both scores coincide so the tie convention has no effect on the value. Average the two identical selected scores.
-/

theorem tdOptimism (m h : Rat) (p : 0 ≤ h) :
    ((m+h)+(m-h))/2 = m ∧ ((m-h)+(m+h))/2 = m ∧
    (tdBest (m+h) (m-h) + tdBest (m-h) (m+h))/2 =
      m+h := by
  unfold tdBest tdChoose tdPick
  split <;> split <;> grind

/-!
## Using a separate evaluation ticket

A different procedure commits to an action on the first draw and reads its value on a fresh draw. Conditional on the selected action, the two evaluation tickets must still have equal probabilities in this experiment. Merely storing the estimates in different arrays cannot enforce this condition.

**Exercise 38.4 · Splitting selection and evaluation.** Allow arbitrary selecting scores u,v. Read the selected action on each of the evaluation pairs (m+h,m−h) and (m−h,m+h). Show that the mean evaluation is m for any rational h.

**Solution.** Fix the action chosen by u,v before inspecting the evaluation tickets. Either choice receives m+h on one evaluation and m−h on the other, so their average is m. This equality uses the common true value of the actions. With unequal true values, evaluation of a poorly chosen action could still fall below the optimum.
-/

theorem tdIndependent (u v m h : Rat) :
    (tdPick (m+h) (m-h) (tdChoose u v) +
      tdPick (m-h) (m+h) (tdChoose u v))/2 = m := by
  cases tdChoose u v <;> simp [tdPick] <;> grind

/-!
# 39. Sampled control targets

Consider a table Q indexed by state and action. On a transition from a cell i to a new state s with reward r, a Q-learning update uses the target r + g times the better of Q(s,false) and Q(s,true). A rule that follows an actual next action b would use its score instead. This difference can matter even when the learner ultimately writes to exactly the same cell.

We will compare the sampled greedy target with a reference table T. In a deterministic environment T could be an optimal action-value table satisfying every transition equation. Under stochastic dynamics we shall instead require a tolerance h on the observed residual at T. Explicitly, the sample target computed at T must be within h of T(i). A valid row also requires a step size a satisfying 0 ≤ a ≤ 1. A sound log consists entirely of valid rows. This is a pathwise hypothesis. A Bellman equation averaged over the next state alone cannot guarantee a small tolerance on every row.

## Measuring error without a chosen worst state

For rational numbers x and y, write Near(E,x,y) for the two inequalities x ≤ y + E and y ≤ x + E. A box of radius E around a table T requires this comparison at every index. There is no need for a maximum error to be attained. The formal argument allows an arbitrary state type S with binary actions.
-/

def tdNear (e x y : Rat) :=
  x ≤ y+e ∧ y ≤ x+e

abbrev TdQ (S : Type) := S × Bool → Rat

def tdBox {S : Type} (e : Rat) (Q T : TdQ S) :=
  ∀ i, tdNear e (Q i) (T i)

def tdHigh {S : Type} (Q : TdQ S) (s : S) :=
  tdBest (Q (s,false)) (Q (s,true))

/-!
**Lemma 39.1 · Comparing two maxima.** If Q lies in the E box around T, then the maximum at any state s in Q lies within E of the maximum there in T.

**Proof.** For each action the Q score is bounded by its T score plus E and therefore by the maximum T score plus E. This bounds the maximum Q score. Reverse the roles to obtain the other inequality. The two maximizing actions are free to differ.
-/

theorem tdHighNear {S : Type} (e : Rat) (Q T : TdQ S)
    (h : tdBox e Q T) (s : S) :
    tdNear e (tdHigh Q s) (tdHigh T s) := by
  have f := h (s,false)
  have t := h (s,true)
  have dom (A : TdQ S) :
      A (s,false) ≤ tdHigh A s ∧
      A (s,true) ≤ tdHigh A s :=
    ⟨(tdDominates _ _).1 false,(tdDominates _ _).1 true⟩
  have d := dom T
  have b := dom Q
  unfold tdNear at f t
  constructor
  · exact (tdDominates _ _).2 _ (by grind) (by grind)
  · exact (tdDominates _ _).2 _ (by grind) (by grind)

/-!
## The observed row

Each update supplies a cell i, a new state s, a reward r and a step size a. The row only needs to describe a single transition. A replay buffer may put two such rows next to one another without the second row starting where the first one ended.
-/

structure TdSample (S : Type) where
  i : S × Bool
  s : S
  r : Rat
  a : Rat

def tdTarget {S : Type} (g : Rat) (Q : TdQ S)
    (x : TdSample S) := x.r + g * tdHigh Q x.s

def tdValid {S : Type} (g h : Rat) (T : TdQ S)
    (x : TdSample S) :=
  0 ≤ x.a ∧ x.a ≤ 1 ∧ tdNear h (tdTarget g T x) (T x.i)

/-!
**Theorem 39.2 · Accuracy of a sampled target.** Suppose the discount g is nonnegative, the row is valid for tolerance h at T, and Q lies in the E box around T. Then the Q target lies within g E + h of T at the sampled cell.

**Proof.** The difference between the two targets at Q and T comes entirely from the next-state maxima. Use the two inequalities of the lemma and scale each by the nonnegative discount. Adding the common reward puts the targets within g E. On each side include the residual bound h for the target at T.
-/

theorem tdTargetNear {S : Type} (g h e : Rat) (Q T : TdQ S)
    (x : TdSample S) (p : 0 ≤ g) (b : tdBox e Q T)
    (v : tdValid g h T x) :
    tdNear (g*e+h) (tdTarget g Q x) (T x.i) := by
  have z := tdHighNear e Q T b x.s
  have l := Rat.mul_le_mul_of_nonneg_left z.1 p
  have r := Rat.mul_le_mul_of_nonneg_left z.2 p
  have w := v.2.2
  unfold tdNear tdTarget at w ⊢
  grind

/-!
**Exercise 39.3 · Following an action.** At nonnegative discount prove that using the recorded next action b gives a target no larger than the greedy target for the same table.

**Solution.** Inspect the Boolean b and use dominance of the maximum on the two next scores. Multiplication by the discount preserves order. Add the observed reward to both sides.
-/

theorem tdFollow {S : Type} (g : Rat) (p : 0 ≤ g)
    (Q : TdQ S) (x : TdSample S) (b : Bool) :
    x.r + g * Q (x.s,b) ≤ tdTarget g Q x := by
  have e : Q (x.s,b) ≤ tdHigh Q x.s := by
    cases b
    · exact (tdDominates _ _).1 false
    · exact (tdDominates _ _).1 true
  exact Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left e p)

/-!
**Exercise 39.4 · Exact on average.** In a single state with a zero table, take equiprobable rewards five and minus five at the same cell. Set g to one half and the gain to one. Check that the mean target is zero while neither row is valid at tolerance four.

**Solution.** Both next scores vanish on either ticket. The targets are therefore five and minus five, with mean zero. The reference score at the sampled cell is zero. Both deviations have size five. The gain constraints pass, but one residual inequality fails on each ticket.
-/

theorem tdMeanOnly :
    let T : TdQ Unit := fun _ => 0
    let x : TdSample Unit := ⟨((),false),(),5,1⟩
    let y : TdSample Unit := ⟨((),false),(),-5,1⟩
    (tdTarget (1/2) T x + tdTarget (1/2) T y)/2 = 0 ∧
    ¬ tdValid (1/2) 4 T x ∧ ¬ tdValid (1/2) 4 T y := by
  unfold tdValid tdNear
  decide +kernel

/-!
# 40. A box for the table

A single update writes only one cell. A later target may depend on that cell even when the new write goes elsewhere. To carry a bound through an arbitrary log we need a statement that is still true after each write. We start with a radius E large enough to absorb the possible target error. In symbols, g E + h ≤ E.

Call the smaller quantity H = g E + h. A full replacement of the sampled cell gives the new radius H there. With a smaller step size we must retain some of its old radius. Tracking the two contributions separately will allow us to count many small updates as one substantial visit.

## A local rule for radii

The old estimate and the incoming target are both estimates of the same number. If the target is more accurate, a partial step interpolates their error budgets. Even when the given radii are loose, the following statement needs only the two interval inclusions.

**Lemma 40.1 · Blending two intervals.** Suppose q is within F of t and y is within H of t. For zero ≤ a ≤ one, the blend M(a,q,y) lies within M(a,F,H) of t.

**Proof.** Multiply the two inequalities for q by 1 − a and the two inequalities for y by a. These coefficients are nonnegative. Add the bounds in corresponding directions. The coefficient of t is one, and the remaining budget is the indicated blend.
-/

theorem tdBlendNear (a f h q y t : Rat)
    (p : 0 ≤ a) (r : a ≤ 1)
    (u : tdNear f q t) (v : tdNear h y t) :
    tdNear (tdMix a f h) (tdMix a q y) t := by
  have n : 0 ≤ 1-a := by grind
  have i := Rat.mul_le_mul_of_nonneg_left u.1 n
  have j := Rat.mul_le_mul_of_nonneg_left u.2 n
  have k := Rat.mul_le_mul_of_nonneg_left v.1 p
  have l := Rat.mul_le_mul_of_nonneg_left v.2 p
  unfold tdNear tdMix
  grind

/-!
## An in-place update

The expression below defines a new table by its lookup operation. The comparison uses decidable equality on states and actions. At the sampled index, read both the old score and its target from the incoming table, then write their blend. A self-loop can make the target depend on the very cell about to be overwritten.
-/

def tdWrite {S : Type} [DecidableEq S] (g : Rat)
    (Q : TdQ S) (x : TdSample S) : TdQ S :=
  fun i => if i = x.i then
    tdMix x.a (Q i) (tdTarget g Q x) else Q i

/-!
**Exercise 40.2 · An untouched cell.** For any index unequal to the sampled index, prove that a lookup after the write returns the old score, without a bound on the gain.

**Solution.** The defining test for the new table fails at this index. The fallback expression reads the incoming table at the same index. This is independent of the value calculated in the other branch.
-/

theorem tdUntouched {S : Type} [DecidableEq S]
    (g : Rat) (Q : TdQ S) (x : TdSample S)
    (i : S × Bool) (h : i ≠ x.i) :
    tdWrite g Q x i = Q i := by
  simp [tdWrite,h]

/-!
## An invariant under arbitrary choices of row

The target estimate is computed from the whole incoming table. When its box bound holds and H ≤ E, the incoming target can be regarded as another observation of the sampled cell with budget E. This loses the improvement on that cell but keeps exactly the information needed before the next row.

**Theorem 40.3 · Box invariance.** Suppose g is nonnegative, g E + h ≤ E, Q lies in the E box around T and the sampled row is valid at tolerance h. Then the updated table lies in that same box.

**Proof.** Inspect an arbitrary index. If it differs from the sampled index, use the untouched-cell calculation. At the sampled index enlarge the target error bound to E. Blend the two estimates with radii E and E. The resulting budget equals E because the two coefficients add to one.
-/

theorem tdKeep {S : Type} [DecidableEq S] (g h e : Rat)
    (Q T : TdQ S) (x : TdSample S) (p : 0 ≤ g)
    (c : g*e+h ≤ e) (b : tdBox e Q T)
    (v : tdValid g h T x) :
    tdBox e (tdWrite g Q x) T := by
  intro i
  by_cases z : i = x.i
  · subst i
    have k := tdTargetNear g h e Q T x p b v
    have l : tdNear e (tdTarget g Q x) (T x.i) := by
      unfold tdNear at k ⊢
      grind
    have m := tdBlendNear _ _ _ _ _ _ v.1 v.2.1 (b x.i) l
    rw [show tdMix x.a e e = e from by unfold tdMix; grind]
      at m
    simpa [tdWrite] using m
  · rw [tdUntouched g Q x i z]
    exact b i

/-!
## An extremal blend

Suppose all we know about the old score and the target are their radii. Could we lower the blend budget uniformly? To test a proposed improvement place both errors on the same side of the truth and use the entire radius of each. This exercise will also serve to distinguish an attainable local budget from a claim about a sequence of updates.

**Exercise 40.4 · The outer endpoint.** For nonnegative F and H take q = t + F and y = t + H. Verify the two interval hypotheses. Prove that any radius B containing their blend around t has B at least M(a,F,H).

**Solution.** Each estimate is its own upper endpoint and is no lower than the center. The blend expands to t + M(a,F,H). Its upper interval inequality for B now forces the desired comparison after cancellation of t. This lower bound on B uses no restriction on a.
-/

theorem tdBlendSharp (a f h b t : Rat)
    (u : 0 ≤ f) (v : 0 ≤ h) :
    tdNear f (t+f) t ∧ tdNear h (t+h) t ∧
    (tdNear b (tdMix a (t+f) (t+h)) t →
      tdMix a f h ≤ b) := by
  unfold tdNear tdMix
  grind

/-!
# 41. What a sweep has to cover

Place all observed transitions into a replay buffer and process them in some order. Perhaps a common transition appears a hundred times while a rare one appears only once. What condition on the buffer would force every cell to benefit from the smaller target bound? For the moment let every gain be one.

A complete sweep is a finite list in which each cell occurs as a sampled index at least once. A cell appearing only as a possible lookup in the next-state maximum has not received an update. Even a cell that supplies the maximum on every row might retain its initial error throughout the sweep.

## Passing a table between workers

The scan processes the rows in order, passing the updated table to the next step. This ordering matters because a later target reads the table changed by earlier updates. Our arguments will allow arbitrary orders without assuming the results of those orders are identical.
-/

def tdScan {S : Type} [DecidableEq S] (g : Rat) :
    TdQ S → List (TdSample S) → TdQ S
  | Q, [] => Q
  | Q, x :: xs => tdScan g (tdWrite g Q x) xs

def tdSound {S : Type} (g h : Rat) (T : TdQ S)
    (xs : List (TdSample S)) :=
  ∀ x ∈ xs, tdValid g h T x

/-!
**Exercise 41.1 · A split scan.** Show that running the scan on a concatenation gives the table obtained by first scanning the prefix and then scanning the suffix on the resulting table.

**Solution.** Induct on the prefix. The empty prefix passes the input through unchanged. At a first row both procedures write the same cell from the same input. Use induction with that new table as input on the remaining prefix.
-/

theorem tdScanAppend {S : Type} [DecidableEq S]
    (g : Rat) (Q : TdQ S) (p s : List (TdSample S)) :
    tdScan g Q (p ++ s) = tdScan g (tdScan g Q p) s := by
  induction p generalizing Q with
  | nil => rfl
  | cons x xs ih => exact ih (tdWrite g Q x)

/-!
**Lemma 41.2 · A sound log.** If g is nonnegative and H = g E + h ≤ E, scanning any list of valid rows at tolerance h preserves membership in the E box around T.

**Proof.** The empty scan changes nothing. On a nonempty list apply box invariance to the first row using its validity. All remaining rows are valid by restriction. Apply induction to this shorter list starting from the new table in the same box.
-/

theorem tdScanBox {S : Type} [DecidableEq S]
    (g h e : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs) :
    tdBox e (tdScan g Q xs) T := by
  induction xs generalizing Q with
  | nil => exact b
  | cons x xs ih =>
    exact ih _ (tdKeep g h e Q T x p c b (v x (by simp)))
      (fun y r => v y (List.mem_cons_of_mem x r))

/-!
## A proof using the first visit

Once a particular cell has received a full update, it has budget H. Another full update gives it budget H again. A write elsewhere preserves its score. We can encode these alternatives in one induction by admitting two reasons to expect the final cell to be accurate. Either the initial score already has budget H or a visit lies ahead.

**Theorem 41.3 · Full replacement.** Under the assumptions of the sound-log lemma, suppose all gains are one. Fix a cell i. If it already has radius H or appears as a sampled cell in the list, then its final radius is at most H. In particular the estimate applies to every cell in a complete sweep.

**Proof.** Induct on the list, allowing the initial table to vary. An empty list leaves only the initial-radius alternative. For a nonempty list the first write preserves the E box. When the write is to i, the new entry is the target and has radius H by the target bound. Otherwise the incoming score at i persists and any promised visit must lie in the suffix. In either case the induction hypotheses hold for the suffix.
-/

theorem tdFull {S : Type} [DecidableEq S]
    (g h e : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (a : ∀ x ∈ xs, x.a = 1) (i : S × Bool)
    (u : tdNear (g*e+h) (Q i) (T i) ∨
      ∃ y ∈ xs, i = y.i) :
    tdNear (g*e+h) (tdScan g Q xs i) (T i) := by
  induction xs generalizing Q with
  | nil => simpa [tdScan] using u
  | cons x xs ih =>
    have w := v x (by simp)
    apply ih _ (tdKeep g h e Q T x p c b w)
      (fun y r => v y (List.mem_cons_of_mem x r))
      (fun y r => a y (List.mem_cons_of_mem x r))
    by_cases z : i = x.i
    · subst i
      left
      have t := tdTargetNear g h e Q T x p b w
      simp only [tdWrite,↓reduceIte,a x (by simp)]
      have o (q y : Rat) : tdMix 1 q y = y := by
        unfold tdMix
        grind
      rw [o]
      exact t
    · rw [tdUntouched g Q x i z]
      rcases u with l|⟨y,r,k⟩
      · exact Or.inl l
      · rcases List.mem_cons.mp r with f|f
        · subst y
          exact (z k).elim
        · exact Or.inr ⟨y,f,k⟩

/-!
## A one-row replay buffer

Take a single state and zero reward. Let its two scores be zero and four and use discount one half. The row writes to the first cell. That row sees the second cell in computing its target. To check whether participation in a lookup counts as coverage we need only compare the two scores after the write.

**Exercise 41.4 · A lookup without a write.** Run the indicated row with gain one. Check that the first score becomes two while the second remains four, even though the maximum read during the update was four.

**Solution.** The larger input score is four, so the target is zero plus one half of four. The full step writes this target to the first cell. The second lookup still returns four because the row never targeted it. Against a zero reference this leaves the original maximum error in place.
-/

theorem tdMissing :
    let Q : TdQ Unit := fun i => if i.2 then 4 else 0
    let x : TdSample Unit := ⟨((),false),(),0,1⟩
    tdHigh Q () = 4 ∧
    tdScan (1/2) Q [x] ((),false) = 2 ∧
    tdScan (1/2) Q [x] ((),true) = 4 := by
  decide +kernel

/-!
# 42. Step sizes inside a sweep

A replay system may deliberately use small step sizes to limit the impact of a noisy transition. In this setting a visit alone guarantees little. A gain of zero even permits every cell to appear in a sweep with the entire table unchanged. The right question is how much direct weight remains on the incoming cell after all writes to that cell.

For an index i write R(i) for the product of 1 − a over rows that write to i. An empty product equals one. This quantity counts only the direct retention of the old score. A later target may feed information from that score back through a self-loop. The bound for every target contains a separate allowance for such dependence.

## The retained fraction at one cell
-/

def tdLeft {S : Type} [DecidableEq S] (i : S × Bool) :
    List (TdSample S) → Rat
  | [] => 1
  | x :: xs => if i = x.i then (1-x.a)*tdLeft i xs
    else tdLeft i xs

/-!
**Exercise 42.1 · Range of the product.** Show that for a sound list the retained fraction at every cell lies between zero and one.

**Solution.** The empty product is one. A row writing elsewhere leaves the suffix product unchanged. At a matching row the extra factor lies between zero and one by validity. Its product with the suffix retention is nonnegative and no larger than the suffix retention, which is at most one by induction.
-/

theorem tdLeftBounds {S : Type} [DecidableEq S]
    (g h : Rat) (T : TdQ S) (i : S × Bool)
    (xs : List (TdSample S)) (v : tdSound g h T xs) :
    0 ≤ tdLeft i xs ∧ tdLeft i xs ≤ 1 := by
  induction xs with
  | nil => unfold tdLeft; decide
  | cons x xs ih =>
    have u := ih (fun y r => v y (List.mem_cons_of_mem x r))
    rw [tdLeft]
    split
    · have a := (v x (by simp)).1
      have b := (v x (by simp)).2.1
      have z := Rat.mul_nonneg a u.1
      exact ⟨Rat.mul_nonneg (by grind) u.1,by grind⟩
    · exact u

/-!
## Local and global budgets

Use E for an error guarantee on every cell and F for a possibly sharper guarantee on a particular cell i. Hold the global target budget H = g E + h fixed during the sweep. The formula for the final budget at i has the same coefficients as in the arithmetic of logged targets, even though the targets now depend on the evolving table.

**Theorem 42.2 · Cellwise error after replay.** Suppose g is nonnegative, H ≤ E, the initial table lies in the E box around T and the log is sound. If the initial score at i is within F of T(i), its final score is within R(i) F + (1 − R(i)) H of T(i).

**Proof.** Induct on the list, keeping the initial table and local budget free. At an empty list the claimed budget is F. In all other cases preserve the global E box by one write. For a write elsewhere keep F and the suffix retention. For a write to i blend F with H according to the gain. Apply induction to the suffix with this blended budget. The coefficient on F becomes the suffix retention times 1 − a. The remaining coefficients add to the complement of that product.
-/

theorem tdLocal {S : Type} [DecidableEq S]
    (g h e f : Rat) (Q T : TdQ S) (i : S × Bool)
    (xs : List (TdSample S)) (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (u : tdNear f (Q i) (T i)) :
    tdNear (tdLeft i xs * f + (1-tdLeft i xs)*(g*e+h))
      (tdScan g Q xs i) (T i) := by
  induction xs generalizing Q f with
  | nil =>
    simp only [tdLeft,tdScan]
    unfold tdNear at u ⊢
    grind
  | cons x xs ih =>
    have w := v x (by simp)
    have k := tdKeep g h e Q T x p c b w
    have l : tdSound g h T xs :=
      fun y r => v y (List.mem_cons_of_mem x r)
    rw [tdScan,tdLeft]
    split
    next z =>
      subst i
      have y := tdTargetNear g h e Q T x p b w
      have j := tdBlendNear _ _ _ _ _ _ w.1 w.2.1 u y
      have t := ih (tdMix x.a f (g*e+h)) _ k l
        (by simpa [tdWrite] using j)
      unfold tdNear tdMix at t
      unfold tdNear
      grind
    next z =>
      exact ih f _ k l (by rw [tdUntouched g Q x i z]
                           exact u)

/-!
## A certificate that ignores order

Say a block covers its cells at level a if every retention is at most 1 − a. A single visit with gain a can suffice. Multiple visits can also qualify. A level above zero forces genuine updates everywhere, which may be unrealistic on a large state space. The local theorem still provides an estimate for a chosen cell in that case.
-/

def tdCover {S : Type} [DecidableEq S] (a : Rat)
    (xs : List (TdSample S)) :=
  ∀ i, tdLeft i xs ≤ 1-a

/-!
**Corollary 42.3 · Effective step size.** Under the global assumptions of the local theorem, a block covering its cells at level a sends the E box into the box of radius M(a,E,H).

**Proof.** At each index use F equal to E. The cellwise budget is H plus the retained fraction times E − H. Because E − H is nonnegative and the retention is at most 1 − a, this is bounded by H plus (1 − a)(E − H), which is M(a,E,H). Enlarge both sides of the interval accordingly.
-/

theorem tdSweep {S : Type} [DecidableEq S]
    (g h e a : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (u : tdCover a xs) :
    tdBox (tdMix a e (g*e+h)) (tdScan g Q xs) T := by
  intro i
  have t := tdLocal g h e e Q T i xs p c b v (b i)
  have n : 0 ≤ e-(g*e+h) := by grind
  have k := Rat.mul_le_mul_of_nonneg_right (u i) n
  unfold tdNear at t
  unfold tdNear tdMix
  grind

/-!
**Exercise 42.4 · Two visits each.** With one state, make four writes in alternating action order, all with gain one half. Verify coverage at level three quarters independently of the four rewards.

**Solution.** Inspect the two possible cell indices. In each case two rows match and two are ignored. Multiplying two retained fractions of one half gives one quarter. The coverage threshold is attained at both cells, and the lookup determining the product never inspects a reward.
-/

theorem tdAlternating (r s t u : Rat) :
    tdCover (3/4) (S := Unit)
      [⟨((),false),(),r,1/2⟩,⟨((),true),(),s,1/2⟩,
       ⟨((),false),(),t,1/2⟩,⟨((),true),(),u,1/2⟩] := by
  rintro ⟨⟨⟩,b⟩
  cases b <;> simp [tdLeft] <;> grind

/-!
# 43. Many sweeps and a noise floor

We can now give a guarantee after a specified number of sweeps. The starting point is a reference table T, a nonnegative discount g at most one, and a nonnegative radius B. Require every row to have residual at most h = (1 − g)B at T. When g is strictly less than one this parametrization makes B the chosen residual bound divided by 1 − g.

A learner beginning in the box of radius B + D has two error budgets. The term D is an excess that we hope to remove. The term B is an allowance for the residuals that may keep returning at every update. This separation leads to a simple feasibility check for a proposed accuracy goal. A bound obtained by shrinking D alone cannot certify a radius smaller than B.

## The effect of one block

Suppose every block has effective gain at least a, with zero ≤ a ≤ one. Define k = 1 − a(1 − g). The following two calculations identify both the improvement factor and its range.
-/

def tdRate (g a : Rat) := 1 - a*(1-g)

/-!
**Exercise 43.1 · Isolating the excess.** Substitute E = B + D and h = (1 − g)B into M(a,E,g E + h). Show that the result is B + k D for arbitrary rational inputs.

**Solution.** Expand the new target budget as g(B + D) + B − g B. The B terms involving g cancel. The blend puts weight 1 − a on D and weight a on g D, while the coefficients on B add to one.
-/

theorem tdExcess (g a b d : Rat) :
    tdMix a (b+d) (g*(b+d)+(1-g)*b) =
      b + tdRate g a * d := by
  unfold tdRate tdMix
  grind

/-!
**Lemma 43.2 · A permissible rate.** Suppose g and a lie in the unit interval and D is nonnegative. Then k lies in the unit interval, k D is nonnegative and the target budget g(B + D) + (1 − g)B is at most B + D.

**Proof.** The quantity a(1 − g) is nonnegative and at most 1 − g, hence at most one. Subtract it from one. Multiplying the resulting nonnegative rate by D preserves nonnegativity. The starting radius exceeds the target budget by (1 − g)D, also nonnegative.
-/

theorem tdRateBounds (g a b d : Rat)
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (s : a ≤ 1)
    (u : 0 ≤ d) :
    (0 ≤ tdRate g a ∧ tdRate g a ≤ 1) ∧
    0 ≤ tdRate g a * d ∧
    g*(b+d)+(1-g)*b ≤ b+d := by
  have l : 0 ≤ 1-g := by grind
  have f := Rat.mul_nonneg r l
  have j := Rat.mul_le_mul_of_nonneg_right s l
  have w := Rat.mul_nonneg l u
  have c : 0 ≤ tdRate g a := by unfold tdRate; grind
  exact ⟨⟨c,by unfold tdRate; grind⟩,
    Rat.mul_nonneg c u,by grind⟩

/-!
## A supplied partition of the log

A log may admit many different partitions into blocks. Give a list of blocks as a certificate and check each one separately. We allow the order of visits, the number of rows, the rewards and the gains to vary. Coverage and soundness are tested against common parameters. Processing the blocks means concatenating them in order and scanning the result.

The power of k in the theorem counts blocks. It does not count individual rows. The proof can therefore describe highly uneven schedules, but applying the bound to an implementation requires a record of the actual partition.
-/

def tdBlocks {S : Type} [DecidableEq S] (g a b : Rat)
    (T : TdQ S) (bs : List (List (TdSample S))) :=
  ∀ xs ∈ bs, tdSound g ((1-g)*b) T xs ∧ tdCover a xs

/-!
**Theorem 43.3 · A finite replay bound.** Let g and a lie in the unit interval and let B and D be nonnegative. If Q starts in the box of radius B + D about T and n blocks pass the common tests, their concatenated scan ends in the box of radius B + k to the power n times D.

**Proof.** Induct on the list of blocks with the excess and starting table free. At zero blocks the power is one. For a first block use the rate lemma to justify the invariant box, then apply the effective-step estimate and isolate the excess. This gives a new excess k D, nonnegative by the same lemma. Use induction on the remaining blocks with the newly computed table. Composition of scans and the power recursion give the claimed radius.
-/

theorem tdMany {S : Type} [DecidableEq S]
    (g a b d : Rat) (Q T : TdQ S)
    (bs : List (List (TdSample S)))
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (s : a ≤ 1)
    (_f : 0 ≤ b) (u : 0 ≤ d) (m : tdBox (b+d) Q T)
    (v : tdBlocks g a b T bs) :
    tdBox (b + tdRate g a ^ bs.length * d)
      (tdScan g Q bs.flatten) T := by
  induction bs generalizing d Q with
  | nil => simpa [tdScan,Rat.pow_zero] using m
  | cons xs bs ih =>
    have w := v xs (by simp)
    have l := tdRateBounds g a b d p q r s u
    have o := tdSweep g _ _ a Q T xs p l.2.2 m w.1 w.2
    rw [tdExcess] at o
    rw [List.flatten_cons,tdScanAppend,List.length_cons,
      Rat.pow_succ,Rat.mul_assoc]
    exact ih _ _ l.2.1 o
      (fun ys t => v ys (List.mem_cons_of_mem xs t))

/-!
## Planning the length of a run

When k is one, further blocks give no improvement from this analysis. When k is smaller, a proposed integer block count can be checked by rational arithmetic. We do not need a real logarithm to locate and verify a crossing of a given threshold.

**Exercise 43.4 · Budget for two blocks.** Set g and a to one half, B to two and D to four. Verify that the certified radius starts at six, equals five after one block and falls below nine halves after two blocks. Compute the radius at that crossing exactly.

**Solution.** The rate is three quarters. Add the floor two to the excesses four, three and nine quarters respectively. The resulting two-block radius is seventeen quarters. This is strictly less than eighteen quarters, whereas the preceding radius exceeds nine halves.
-/

theorem tdBudget :
    let k := tdRate (1/2) (1/2)
    2 + k^0 * 4 = 6 ∧ 2 + k^1 * 4 = 5 ∧
    2 + k^2 * 4 = 17/4 ∧ (17/4 : Rat) < 9/2 := by
  decide +kernel

/-!
# 44. A sharp deterministic example

The proof of the replay bound ignores the order in which new values propagate through the table. At every step it allows the maximum to come from a cell that still has its old error. Can this situation actually occur in successive sweeps, with a nonzero residual allowance and partial gains?

**Figure 44 · Two complete sweeps.** Each pair of writes reduces the excess above two by the factor three quarters. The displayed values are common scores at block boundaries.

Use one state with two actions. Every transition returns to that state and pays one. Set the discount and both gains to one half. In each block write first to false and then to true. Use the zero table as a reference and initialize both scores to the same value above two. The reference deliberately incurs a residual. This is an example about the accuracy implied by the residual test, which allows references other than the exact optimum of the observed dynamics.

## A constant input and a two-row block
-/

def tdFlat (z : Rat) : TdQ Unit := fun _ => z

def tdFirst : TdSample Unit := ⟨((),false),(),1,1/2⟩

def tdLast : TdSample Unit := ⟨((),true),(),1,1/2⟩

def tdPair := [tdFirst,tdLast]

/-!
**Exercise 44.1 · Admission to the bound.** For the zero reference, verify soundness of this block at tolerance one and coverage at level one half.

**Solution.** Each target computed from the reference is exactly one. Both gains are in the unit interval. Since each of the two cells receives one write with gain one half, both retained fractions are one half. These checks give the two required conditions.
-/

theorem tdPairValid :
    tdSound (1/2) 1 (tdFlat 0) tdPair ∧
    tdCover (1/2) tdPair := by
  constructor
  · intro x u
    simp only [tdPair,List.mem_cons,List.not_mem_nil,
      or_false] at u
    rcases u with rfl|rfl <;>
      unfold tdValid tdNear <;> decide +kernel
  · rintro ⟨⟨⟩,b⟩
    cases b <;> decide +kernel

/-!
## The maximum survives the first write

Take the common incoming score to be z = 2 + D. Both actions initially achieve the maximum. Updating the first action produces the number y = 2 + 3D/4. As long as D is nonnegative this cannot exceed z. The second action therefore keeps the old maximum available until its own update. After that update the table is constant again.

**Proposition 44.2 · One exact block.** For any nonnegative rational D the block sends the constant table 2 + D to the constant table 2 + (3/4)D.

**Proof.** The first target is 1 + z/2, so the average of z and this target is y. The second score remains z. Since y ≤ z the maximum for the second target is still z, giving that action the same new score y. The second write preserves the first cell. Check the resulting equality of tables on both indices.
-/

theorem tdPairStep (d : Rat) (u : 0 ≤ d) :
    tdScan (1/2) (tdFlat (2+d)) tdPair =
      tdFlat (2+(3/4)*d) := by
  let Q := tdFlat (2+d)
  let P := tdWrite (1/2) Q tdFirst
  have q : tdHigh Q () = 2+d := by
    simp [tdHigh,Q,tdFlat,tdBest,tdPick,tdChoose]
  have l : P ((),false) = 2+(3/4)*d := by
    simp [P,tdWrite,tdFirst,tdTarget,q,tdMix]
    unfold Q tdFlat
    grind
  have r : P ((),true) = 2+d := by
    simp [P,tdWrite,tdFirst,Q,tdFlat]
  have p : tdHigh P () = 2+d := by
    have z : 2+(3/4)*d ≤ 2+d := by grind
    simp [tdHigh,l,r,tdBest,tdChoose,z,tdPick]
  change tdWrite (1/2) P tdLast = _
  funext i
  rcases i with ⟨⟨⟩,b⟩
  cases b
  · simpa [tdWrite,tdLast,tdFlat] using l
  · simp [tdWrite,tdLast,tdTarget,p,r,tdMix,tdFlat]
    grind

/-!
## The same obstruction at every scale of time

A single locally sharp update need not make a global bound sharp. Here the equality of the two scores after a block allows the same construction to run again. We can prescribe the number of blocks before constructing the experiment or use the same repeated block indefinitely and stop at any finite index.

**Theorem 44.3 · Simultaneous attainment.** For every natural n and nonnegative D, scanning n copies of the block from the constant table 2 + D gives the constant table with value 2 + (3/4)ⁿD.

**Proof.** Induct on n allowing D to vary. At zero the input is unchanged. Read the first block using the preceding calculation. The new excess is three quarters of D and is nonnegative. Apply induction on the remaining copies and combine the factors of three quarters.
-/

theorem tdPairExact (n : Nat) (d : Rat) (u : 0 ≤ d) :
    tdScan (1/2) (tdFlat (2+d))
      (List.replicate n tdPair).flatten =
      tdFlat (2+(3/4)^n*d) := by
  induction n generalizing d with
  | zero => simp [tdScan,Rat.pow_zero]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,tdScanAppend,
      tdPairStep d u,ih _ (Rat.mul_nonneg (by decide +kernel) u),
      Rat.pow_succ,Rat.mul_assoc]

/-!
## What sharpness means here

The upper-bound theorem measures distance to a supplied reference table. To preclude a smaller radius for the same class of logs and references, we need a lower bound that follows from membership of this very output in a proposed box. Looking at one of the two cells suffices.

**Exercise 44.4 · A necessary radius.** With n and D as before, suppose the output of the repeated scan lies in a box of radius E around the zero table. Prove that E is at least the value 2 + (3/4)ⁿD.

**Solution.** Substitute the exact constant table into the box hypothesis. Inspect the upper inequality at the false cell. The reference score there is zero, leaving the necessary comparison. In particular, when D is zero even an arbitrarily long finite run still requires radius two about this reference.
-/

theorem tdNecessary (n : Nat) (d e : Rat) (u : 0 ≤ d)
    (b : tdBox e (tdScan (1/2) (tdFlat (2+d))
      (List.replicate n tdPair).flatten) (tdFlat 0)) :
    2 + (3/4)^n * d ≤ e := by
  rw [tdPairExact n d u] at b
  have h := (b ((),false)).1
  simpa [tdFlat,Rat.zero_add] using h

/-!
# 45. When does the greedy action settle?

A dispatcher may care about the next instruction issued by the controller more than the number stored in any particular cell. If the benefit of one instruction over the other is large, considerable numerical uncertainty might be harmless. If the actions are almost tied, a small error could reverse the instruction.

In this chapter the reference T is again supplied. A statement about choosing the best action under T is a statement about its ranking of actions. Interpreting this ranking as optimal control requires a separate reason to trust the reference. In particular a low empirical residual on a selected replay buffer does not by itself connect a ranking to performance under a different distribution of transitions.

## Evaluating a choice on a second table

Let the greedy action at a state s be the action chosen by comparing the two scores there, with true preferred on a tie. First connect this choice to the maximum used in the target. The link is worth making explicit because a choice may be read on a table other than the one that selected it.
-/

def tdAct {S : Type} (Q : TdQ S) (s : S) :=
  tdChoose (Q (s,false)) (Q (s,true))

/-!
**Exercise 45.1 · The score of the chosen action.** Show that the Q score of its own greedy action at s is the maximum Q score at that state.

**Solution.** Unfold the definition of the maximum. It reads the score using the same Boolean selected by the action rule. Inspect that Boolean. In each case the lookup by index coincides with the corresponding branch of the two-score picker.
-/

theorem tdOwn {S : Type} (Q : TdQ S) (s : S) :
    Q (s,tdAct Q s) = tdHigh Q s := by
  unfold tdHigh tdBest tdAct
  cases tdChoose (Q (s,false)) (Q (s,true)) <;> rfl

/-!
**Theorem 45.2 · The cost of acting on Q.** If Q lies in the E box around T, then at every state the T score of the action chosen by Q is at most 2 E below the maximum T score.

**Proof.** The maximum T score is at most the maximum Q score plus E by the comparison of maxima. The maximum Q score is the Q score of the chosen action. At that index the Q score is at most the T score plus E. Add the two allowances, keeping the action fixed in the second comparison.
-/

theorem tdLoss {S : Type} (e : Rat) (Q T : TdQ S)
    (m : tdBox e Q T) (s : S) :
    tdHigh T s - T (s,tdAct Q s) ≤ 2*e := by
  have u := (tdHighNear e Q T m s).2
  have v := (m (s,tdAct Q s)).1
  rw [tdOwn Q s] at v
  grind

/-!
## Why the threshold needs slack

It is tempting to conclude that a reference gap of at least twice the current radius forces the preferred action. At exact equality the lower endpoint for the better action can coincide with the upper endpoint for the other. A tie in the learned table may then be resolved in the wrong direction.

**Exercise 45.3 · Equality at the threshold.** For any positive E take a single state with reference scores 2 E and zero in false,true order. Give both learned actions score E. Show that the learned table is in the E box and the loss of its greedy action on the reference is exactly 2 E.

**Solution.** The learned false score falls short by E and the learned true score exceeds its reference by E. The learned tie chooses true. The reference maximum is the positive score 2 E on false, whereas true earns zero. This realizes both error allowances in the theorem at once.
-/

theorem tdTie (e : Rat) (p : 0 < e) :
    let T : TdQ Unit := fun i => if i.2 then 0 else 2*e
    let Q := tdFlat e
    tdBox e Q T ∧ tdHigh T () - T ((),tdAct Q ()) = 2*e := by
  dsimp only
  constructor
  · rintro ⟨⟨⟩,b⟩
    cases b <;> simp [tdNear,tdFlat] <;> grind
  · have z : ¬ 2*e ≤ 0 := by grind
    simp [tdAct,tdFlat,tdChoose,tdHigh,tdBest,tdPick,z]
    grind

/-!
## A stopping certificate that survives further writes

The replay calculation gives a sufficient test for the greedy action to have settled at a specified state. Let E be the radius certified after n blocks. We ask that every action different from the reference choice lose strictly more than 2 E on that reference. The test is local in the state even when the table bound came from global coverage.

Future writes need only satisfy the validity conditions. They may focus on a small subset of cells, or they may revisit the state in question at every step. The excess above the floor remains nonnegative, so the box already reached is itself invariant. Thus we can give a single certificate for every further finite continuation without assuming continued exploration.

**Theorem 45.4 · Stable greedy instruction.** Under the assumptions of the finite replay bound, write E = B + kⁿD for its certified radius after n blocks. Fix a state s where every action other than the reference choice loses strictly more than 2 E in reference score. After scanning the blocks followed by any list sound at tolerance (1 − g)B, the learned greedy action at s equals the reference choice there.

**Proof.** The block scan puts the table in the E box. The excess kⁿD is nonnegative since the rate and D are nonnegative. Apply the target-budget inequality with this excess to see that the sound suffix preserves the E box. The loss theorem now bounds the loss of the final action by 2 E. If the action differed from the reference choice it would violate the strict gap assumption. The argument also applies when the suffix is empty.
-/

theorem tdStable {S : Type} [DecidableEq S]
    (g a b d : Rat) (Q T : TdQ S)
    (bs : List (List (TdSample S))) (xs : List (TdSample S))
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (t : a ≤ 1)
    (f : 0 ≤ b) (u : 0 ≤ d) (m : tdBox (b+d) Q T)
    (v : tdBlocks g a b T bs) (w : tdSound g ((1-g)*b) T xs)
    (s : S)
    (gap : ∀ j, j ≠ tdAct T s →
      2*(b + tdRate g a ^ bs.length*d) <
        tdHigh T s - T (s,j)) :
    tdAct (tdScan g Q (bs.flatten ++ xs)) s = tdAct T s := by
  rw [tdScanAppend]
  have l := tdMany g a b d Q T bs p q r t f u m v
  have k := (tdRateBounds g a b d p q r t u).1.1
  have n : 0 ≤ tdRate g a ^ bs.length * d :=
    Rat.mul_nonneg (Rat.pow_nonneg k) u
  have c := (tdRateBounds g a b _ p q r t n).2.2
  have z := tdScanBox g _ _ _ T xs p c l w
  have y := tdLoss _ _ T z s
  apply Classical.byContradiction
  intro h
  exact Rat.not_le.mpr (gap _ h) y

/-!
# 46. What a log can identify

An operator proposes a new dispatch policy. The safety team has the output of an old policy, a record of the probabilities it used and a simulator of the new one. The new rule sometimes sends the last vehicle across the river. In the data the old rule never did that. Should the simulator receive credit for delays it says were avoided?

We begin with a population experiment. Each index describes a possible episode, including the outcome of any random events that a specified action sequence could encounter. A list enumerates the atoms under study. A mass function gives a rational weight to each occurrence and a payoff function supplies the return. Ordinary probability laws use nonnegative weights summing to one. Signed weights will also be useful for differences of laws. A missing episode in a finite sample alone does not imply that its population mass is zero.
-/

section

variable {I : Type}

def offSum (f : I → Rat) : List I → Rat
  | [] => 0
  | i :: xs => f i + offSum f xs

def offVal (xs : List I) (p y : I → Rat) :=
  offSum (fun i => p i * y i) xs

/-!
**Lemma 46.1 · Same readings on the list.** If functions f and g agree on every index in the list, their sums agree even when they differ elsewhere.

**Proof.** Remove the head. The assumption identifies the two head readings and restricts to the tail. Apply induction there, starting from two zero sums.
-/

theorem offEq (xs : List I) (f g : I → Rat)
    (h : ∀ i ∈ xs, f i = g i) :
    offSum f xs = offSum g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [offSum, offSum, h.1, ih h.2]

/-!
**Exercise 46.2 · Comparing two totals.** Prove the analogous order statement with weak inequalities in place of equalities.

**Solution.** Split the head from the tail as before. Add the head inequality to the tail inequality obtained by induction.
-/

theorem offLe (xs : List I) (f g : I → Rat)
    (h : ∀ i ∈ xs, f i ≤ g i) :
    offSum f xs ≤ offSum g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [offSum, offSum]
    have := ih h.2
    grind

/-!
## A common world

Compare two dispatch rules by evaluating both on the same payoff function. The data may determine their difference even when they do not determine either level. A consequence of the next identity is that a cell to which both rules assign the same weight drops out of their comparison.

**Proposition 46.3 · The signed contrast.** The difference of the values of p and q on y equals the value of their pointwise difference on y.

**Proof.** At each occurrence collect the two multiples of the same payoff. The empty list contributes zero. For a nonempty list combine the head identity with the inductive identity for the remainder.
-/

theorem offDiff (xs : List I) (p q y : I → Rat) :
    offVal xs p y - offVal xs q y =
      offVal xs (fun i => p i - q i) y := by
  unfold offVal
  induction xs <;> simp only [offSum] <;> grind

/-!
**Exercise 46.4 · How much does duplication matter?** Calculate the reading on two copies of i. Determine when duplicating a recorded atom doubles its contribution.

**Solution.** Each occurrence is read at its original weight and gives the same product. Their sum is twice the single product. This uses unchanged weights, so renormalizing a distribution would be a separate operation.
-/

theorem offTwice (i : I) (p y : I → Rat) :
    offVal [i,i] p y = 2 * p i * y i := by
  simp only [offVal, offSum]
  grind

/-!
# 47. Importance weights at zero mass

One way to use behavior data is to pay an episode according to how much more often the target would produce it. The word more obscures a boundary case. At a point which behavior never visits, no finite payment can create positive target mass. Separate the arithmetic of division from the inference about what is observable.

**Figure 47 · The coverage test.** A positive target mass needs support under behavior. A zero of both laws contributes nothing.

Write b for behavior mass and p for target mass. Define the importance weight to be zero on a behavior null cell. Elsewhere take p divided by b. We use a mask that throws away the target mass of every behavior null cell. The mask acts on any function, including a signed contrast.
-/

def offW (b p : I → Rat) (i : I) :=
  if b i = 0 then 0 else p i / b i

def offSeen (b p : I → Rat) (i : I) :=
  if b i = 0 then 0 else p i

def offIS (xs : List I) (b w y : I → Rat) :=
  offVal xs b (fun i => w i * y i)

/-!
**Lemma 47.1 · Mass after weighting.** The product of behavior mass and importance weight equals the masked target mass at every cell.

**Proof.** Split on zero behavior mass. On a null cell the chosen product and mask are zero. Otherwise multiply out the ratio and cancel the nonzero denominator.
-/

theorem offReweight (b p : I → Rat) (i : I) :
    b i * offW b p i = offSeen b p i := by
  unfold offW offSeen
  split <;> grind

/-!
**Exercise 47.2 · What does the weighted reading estimate?** Express the population reading with importance weights as a value under a masked law.

**Solution.** Reassociate the three factors at each index, apply the mass identity there and use equality of sums. No normalization by the surviving mass occurs.
-/

theorem offObserved (xs : List I) (b p y : I → Rat) :
    offIS xs b (offW b p) y =
      offVal xs (offSeen b p) y := by
  apply offEq
  intro i _
  have := offReweight b p i
  grind

/-!
## Coverage on the relevant support

The next condition is asymmetric. A behavior-only cell causes no loss. The target-only cells are the problem. This matters for a proposed rule that discontinues an old route but never introduces a new one.

**Theorem 47.3 · Exact recovery under coverage.** Suppose that on the list every zero of b is a zero of p. For every payoff y the weighted population value is the target value.

**Proof.** Use the masked identity. The mask changes no target entry on the list. At a zero of b this follows from coverage, and elsewhere from the definition.
-/

theorem offCover (xs : List I) (b p y : I → Rat)
    (h : ∀ i ∈ xs, b i = 0 → p i = 0) :
    offIS xs b (offW b p) y = offVal xs p y := by
  rw [offObserved]
  apply offEq
  intro i hi
  unfold offSeen
  split
  · next e => rw [h i hi e]
  · rfl

/-!
**Exercise 47.4 · Can a different finite weight help?** Show that a behavior null cell cannot be made to have a nonzero weighted mass by changing its weight.

**Solution.** Every possible multiplier is a rational number. Multiplication by zero annihilates it, irrespective of the convention for importance weights.
-/

theorem offNull (b w : I → Rat) (i : I) (h : b i = 0) :
    b i * w i = 0 := by rw [h, Rat.zero_mul]

/-!
# 48. A trajectory ratio from local decisions

At each step the log contains a conditional probability for the chosen action. A new policy may choose it with a different probability. The environment then produces a transition and reward. Suppose that the environment factors on a specified path are the same under the two policies. How do the local checks combine?

**Figure 48 · A growing payment.** After one fair choice the path ratio is two. Two more matching decisions double it twice.

Use one record per decision, storing behavior and target factors and a common environment factor. Include the probability of a particular reward in that last factor when it is random. A history-dependent rule is allowed because the list refers to one fixed history. An initial common factor could be included by adding a record whose two action factors are one.
-/

structure OffStep where
  old : Rat
  new : Rat
  env : Rat

def offProd (f : OffStep → Rat) : List OffStep → Rat
  | [] => 1
  | a :: s => f a * offProd f s

def offOld (a : OffStep) := a.old * a.env
def offNew (a : OffStep) := a.new * a.env
def offRatio (a : OffStep) := a.new / a.old

/-!
**Proposition 48.1 · One decision.** At a step with nonzero behavior action factor, multiplying the old joint factor by the local ratio gives the new joint factor.

**Proof.** Cancel the old action factor before multiplying by the common environment factor. The environment factor itself can be zero.
-/

theorem offStepEq (a : OffStep) (h : a.old ≠ 0) :
    offOld a * offRatio a = offNew a := by
  unfold offOld offNew offRatio
  have := Rat.div_mul_cancel (a := a.new) h
  grind

/-!
**Exercise 48.2 · Prefix and continuation.** Show that the product reading on a concatenation is the product of the two readings.

**Solution.** Induct on the prefix. Its empty product is one. Each additional factor passes outside the product of the remainder and the continuation by associativity.
-/

theorem offConcat (s t : List OffStep)
    (f : OffStep → Rat) :
    offProd f (s ++ t) = offProd f s * offProd f t := by
  induction s <;> simp_all [offProd, Rat.mul_assoc]

/-!
## Conditioning before multiplying

A target action probability may itself be a function of the entire earlier path. It must be evaluated on that very prefix when writing the ratio. A ratio of marginal action frequencies may correspond to no policy that produced the logged path.

**Theorem 48.3 · Pathwise cancellation.** If every old action factor on the path is nonzero, the old path mass times the product of local ratios equals the new path mass.

**Proof.** For an empty path all three quantities equal one. At a head step apply the local identity and at the rest use induction. Commute the head ratio past the old mass of the rest to pair the matching factors.
-/

theorem offPath (s : List OffStep)
    (h : ∀ a ∈ s, a.old ≠ 0) :
    offProd offOld s * offProd offRatio s =
      offProd offNew s := by
  induction s with
  | nil => simp [offProd]
  | cons a s ih =>
    simp only [List.forall_mem_cons] at h
    have u := offStepEq a h.1
    have v := ih h.2
    simp only [offProd]
    grind

/-!
**Exercise 48.4 · A long sequence of fair choices.** A deterministic target insists on the same choice at n binary decisions that behavior makes fairly. With unit environment factors, show that the importance product on the specified path is two to the n.

**Solution.** Each ratio is two. Removing one record therefore divides the claimed product by two until the empty path has product one.
-/

theorem offFair (n : Nat) :
    offProd offRatio
      (List.replicate n ⟨1/2,1,1⟩) = (2 : Rat)^n := by
  have u : offRatio ⟨1/2,1,1⟩ = 2 := by
    unfold offRatio
    dsimp
    grind
  induction n with
  | zero => simp [offProd]
  | succ n ih =>
    rw [List.replicate_succ, offProd, u, ih, Rat.pow_succ]
    exact Rat.mul_comm _ _

/-!
# 49. The mass left behind

For the last vehicle, how large a loss can the missing trip conceal? Assume the unit of payoff has been chosen so all returns lie between zero and one. A limit of one hour, or a fixed cost cap, must have operational meaning. Merely rescaling by the largest return observed in the log offers no such guarantee on an unseen route.

For a nonnegative target the missing mass is an upper bound on the loss in the masked reading. To see the exact role of this quantity, allow even the hidden payoff to be specified by the adversary. In this chapter the two candidate extremes modify only the unobserved part of the experiment.
-/

def offHole (b p : I → Rat) (i : I) :=
  if b i = 0 then p i else 0

def OffUnit (y : I → Rat) :=
  ∀ i, 0 ≤ y i ∧ y i ≤ 1

/-!
**Lemma 49.1 · An exact remainder.** Subtract the population importance reading from the target value. The remainder equals the value on the missing part of the target.

**Proof.** Replace the weighted reading by the masked value and use the signed contrast. Subtract the mask from the target at each cell. What survives is the hole function.
-/

theorem offGap (xs : List I) (b p y : I → Rat) :
    offVal xs p y - offIS xs b (offW b p) y =
      offVal xs (offHole b p) y := by
  rw [offObserved, offDiff]
  apply offEq
  intro i _
  simp only [offSeen, offHole]
  split <;> grind

/-!
**Exercise 49.2 · A total with no signal.** Prove that summing a constant zero function on any list gives zero.

**Solution.** The empty case is definitional. Adding a zero head preserves the induction value zero.
-/

theorem offZero (xs : List I) :
    offSum (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [offSum] <;> grind

/-!
**Theorem 49.3 · The missing mass bound.** For any nonnegative mass q on the list and any unit payoff, its value lies between zero and the total mass q. This includes q equal to the hole of a nonnegative target.

**Proof.** Compare each term with zero and with its own mass. For the upper bound multiply the unit ceiling by the nonnegative mass. Sum both comparisons and use the zero total.
-/

theorem offUnitBound (xs : List I) (q y : I → Rat)
    (hq : ∀ i ∈ xs, 0 ≤ q i) (hy : OffUnit y) :
    0 ≤ offVal xs q y ∧ offVal xs q y ≤ offSum q xs := by
  constructor
  · rw [← offZero xs]
    apply offLe
    intro i hi
    exact Rat.mul_nonneg (hq i hi) (hy i).1
  · apply offLe
    intro i hi
    have := Rat.mul_le_mul_of_nonneg_left
      (hy i).2 (hq i hi)
    simpa using this

/-!
-/

def offFill (b y : I → Rat) (a : Rat) (i : I) :=
  if b i = 0 then a else y i

/-!
**Exercise 49.4 · A completion that reaches the ceiling.** Keep the original payoff wherever behavior is nonzero and assign one elsewhere. Show that the importance reading is unchanged and the missing contribution equals the entire missing mass.

**Solution.** On a behavior null cell the masked reading vanishes, and on every other cell the payoff stays fixed. In the missing term the payoff multiplies the hidden mass by one. Everywhere else the hidden mass is zero.
-/

theorem offFull (xs : List I) (b p y : I → Rat) :
    offIS xs b (offW b p) (offFill b y 1) =
      offIS xs b (offW b p) y ∧
    offVal xs (offHole b p) (offFill b y 1) =
      offSum (offHole b p) xs := by
  rw [offObserved, offObserved]
  constructor <;> apply offEq <;> intro i _
  · simp only [offSeen, offFill]
    split <;> simp
  · simp only [offHole, offFill]
    split <;> simp

/-!
# 50. Capping a weight

Even a supported trip can be hard to value. A single episode may carry most of the estimate. A common response is to cap its importance weight at a budget c. A population calculation tells us precisely which mass is discarded. That calculation is useful before asking what the cap does to the sampling distribution.

**Figure 50 · A cap discards mass.** For a positive ceiling the clipped weight follows the diagonal up to the ceiling and then stays constant. The rising continuation is the original weight.

We work with an arbitrary weight w so that the result also applies to an estimated ratio. With such a weight the reference point is its own uncapped reading. The gap relative to the true target has a second component whenever the original weight was already wrong.
-/

def offCap (w : I → Rat) (c : Rat) (i : I) :=
  if c < w i then c else w i

def offLost (b w : I → Rat) (c : Rat) (i : I) :=
  b i * (w i - offCap w c i)

/-!
**Lemma 50.1 · A ceiling and its slack.** At each cell of nonnegative behavior mass, a capped weight is at most both the original weight and the ceiling, and the discarded mass is nonnegative.

**Proof.** Check the two branches of the cap. In either branch subtracting the capped weight from the original gives a nonnegative slack. Multiply by the behavior mass.
-/

theorem offCeiling (b w : I → Rat) (c : Rat) (i : I)
    (h : 0 ≤ b i) :
    offCap w c i ≤ w i ∧ offCap w c i ≤ c ∧
    0 ≤ offLost b w c i := by
  unfold offLost offCap
  split <;> refine ⟨by grind, by grind, ?_⟩ <;>
    exact Rat.mul_nonneg h (by grind)

/-!
**Exercise 50.2 · Move a factor to the law.** Show that weighting the payoff by w gives the same value as weighting each behavior mass by w.

**Solution.** Reassociate the three factors in each summand. The new masses need not sum to one.
-/

theorem offLaw (xs : List I) (b w y : I → Rat) :
    offIS xs b w y =
      offVal xs (fun i => b i * w i) y := by
  apply offEq
  intro i _
  exact (Rat.mul_assoc ..).symm

/-!
**Proposition 50.3 · The price of clipping.** The uncapped population reading minus the capped reading equals the value of the discarded mass against the payoff.

**Proof.** Move both weights to the behavior law and take the difference. Factor the common behavior mass from each difference of weighted masses.
-/

theorem offClip (xs : List I) (b w y : I → Rat)
    (c : Rat) :
    offIS xs b w y - offIS xs b (offCap w c) y =
      offVal xs (offLost b w c) y := by
  rw [offLaw, offLaw, offDiff]
  apply offEq
  intro i _
  unfold offLost
  grind

/-!
**Exercise 50.4 · A guarantee without tail smoothness.** For nonnegative behavior masses and unit payoffs prove that capping decreases the population reading by a quantity between zero and the sum of discarded masses.

**Solution.** Insert the exact difference into both inequalities. The preceding ceiling lemma permits the application of the unit payoff bound with discarded mass as the law.
-/

theorem offClipBound (xs : List I) (b w y : I → Rat)
    (c : Rat) (hb : ∀ i, 0 ≤ b i) (hy : OffUnit y) :
    let d := offIS xs b w y - offIS xs b (offCap w c) y
    0 ≤ d ∧ d ≤ offSum (offLost b w c) xs := by
  dsimp only
  rw [offClip]
  exact offUnitBound xs _ y
    (fun i _ => (offCeiling b w c i (hb i)).2.2) hy

/-!
# 51. One rare success

An extreme logging problem can be specified by two cells. A target always succeeds. Behavior succeeds with probability p and otherwise fails. The payoff is one on success and zero on failure. On a single draw the capped estimate is c on success and zero otherwise, provided c is no larger than the uncapped weight. We can also study any chosen payment c directly.

The population estimate is the mean of the two payments. Accuracy on one draw is a different criterion. Its squared error compares each realized payment against the target value one before taking the average. Confusing the two operations hides a useful example in which the best estimate within a family is biased.
-/

def offRisk (p c : Rat) :=
  p * (c - 1)^2 + (1 - p) * (0 - 1)^2

/-!
**Proposition 51.1 · Splitting the risk.** For success probability p and payment c the mean squared error is the squared bias plus p(1 − p)c².

**Proof.** Expand the two branch losses. The squared bias contributes a quadratic coefficient of p squared. The remaining coefficient is p minus p squared, which gives the stated product.
-/

theorem offSplit (p c : Rat) :
    offRisk p c = (p*c - 1)^2 + p*(1-p)*c^2 := by
  unfold offRisk
  grind

/-!
**Exercise 51.2 · Enforce unbiasedness.** At positive p show that paying one over p has mean one and risk one over p minus one.

**Solution.** Use cancellation for the mean. For the risk substitute in the decomposition, remove the zero bias and cancel one factor of p against one reciprocal.
-/

theorem offUnbiased (p : Rat) (hp : 0 < p) :
    p * (1/p) = 1 ∧ offRisk p (1/p) = 1/p - 1 := by
  rw [offSplit]
  have h : p * (1/p) = 1 := by grind
  constructor
  · exact h
  · rw [h]
    grind

/-!
## The comparison class matters

A constant answer of one would exploit the knowledge that the target always succeeds. Here we restrict the estimate to payments triggered by observed success. This restriction captures a decision about weighting the observed reward. It cannot support a lower bound on estimators allowed to use more information.

**Theorem 51.3 · The best triggered payment.** For every nonnegative p, the risk at payment one is at most the risk at any rational payment c.

**Proof.** Subtract the two risks. Failure contributes the same loss in each. What remains is p(c − 1)². A square is nonnegative, as is p.
-/

theorem offBestPay (p c : Rat) (h : 0 ≤ p) :
    offRisk p 1 ≤ offRisk p c := by
  have s : 0 ≤ (c-1)*(c-1) := by
    by_cases a : 0 ≤ c-1
    · exact Rat.mul_nonneg a a
    · have := Rat.mul_nonneg
        (show 0 ≤ 1-c by grind) (show 0 ≤ 1-c by grind)
      grind
  have := Rat.mul_nonneg h s
  unfold offRisk
  grind

/-!
**Exercise 51.4 · Three fair decisions.** Evaluate the risks at success probability one eighth with payments eight, two and one. Order the three choices by risk.

**Solution.** The uncapped payment makes an error of seven on success. Payment two has squared error one in both cases. Payment one has zero error on success and unit error on failure. Substitution gives seven, one and seven eighths respectively.
-/

theorem offThree :
    offRisk (1/8) 8 = 7 ∧ offRisk (1/8) 2 = 1 ∧
    offRisk (1/8) 1 = 7/8 ∧ (7:Rat) > 1 ∧
    (1:Rat) > 7/8 := by
  unfold offRisk
  grind

/-!
# 52. Two chances to get a value right

Suppose a route planner can predict the return of every trip, including those absent from the log. Let m be this prediction. We could evaluate m under the target law and then use a reweighted log to correct the observed residuals. This is a population version of a doubly robust score. We will derive the term that controls its error.

**Figure 52 · A residual correction.** Evaluate the predictor under the target and add a reweighted residual from behavior.

A crucial assumption is access to the target average of the prediction. In a contextual bandit this may come from summing a known action distribution against a table at each context. In a sequential problem it may require a model of the state process. Treating that calculation as free can hide most of the evaluation problem.
-/

def offDR (xs : List I) (b p w m y : I → Rat) :=
  offVal xs p m + offIS xs b w (fun i => y i - m i)

/-!
**Lemma 52.1 · A row of the correction.** At a cell with masses b and p, weight w, prediction m and reward y, the error of the corrected contribution factors as the mass error times the residual.

**Proof.** Subtract the true contribution from the predicted contribution and the correction. Factor y minus m from both resulting terms.
-/

theorem offRow (b p w m y : Rat) :
    p*m + b*(w*(y-m)) - p*y = (b*w-p)*(y-m) := by
  grind

/-!
**Exercise 52.2 · A product error over the log.** Derive the exact error of the corrected population reading as a signed value on the residuals with masses equal to reweighted behavior minus target.

**Solution.** Use the row identity for the head and the induction hypothesis for the rest. The three empty totals are zero. No sign restrictions are required in this identity.
-/

theorem offProduct (xs : List I) (b p w m y : I → Rat) :
    offDR xs b p w m y - offVal xs p y =
      offVal xs (fun i => b i * w i - p i)
        (fun i => y i - m i) := by
  unfold offDR offIS offVal
  induction xs with
  | nil => simp only [offSum]; grind
  | cons i xs ih =>
    simp only [offSum]
    have := offRow (b i) (p i) (w i) (m i) (y i)
    grind

/-!
**Theorem 52.3 · Local double robustness.** Suppose at each listed cell that either the weighted mass is right or the prediction is right. Then the corrected value is exact.

**Proof.** The correct component can vary across cells. At each cell one factor of the product vanishes. The total error is a sum of zeros and hence vanishes.
-/

theorem offEither (xs : List I) (b p w m y : I → Rat)
    (h : ∀ i ∈ xs, b i * w i = p i ∨ m i = y i) :
    offDR xs b p w m y = offVal xs p y := by
  have t := offProduct xs b p w m y
  have z : offVal xs (fun i => b i * w i - p i)
      (fun i => y i - m i) = 0 := by
    rw [← offZero xs]
    apply offEq
    intro i hi
    dsimp only
    rcases h i hi with a | a <;> rw [a] <;> grind
  grind

/-!
**Exercise 52.4 · Where must the simulator be right?** For the exact importance weight, prove that it suffices for m to equal y on all behavior null cells in the list.

**Solution.** Choose prediction correctness on null cells. Off the null set the importance identity gives the target mass itself. Apply local double robustness.
-/

theorem offRepair (xs : List I) (b p m y : I → Rat)
    (h : ∀ i ∈ xs, b i = 0 → m i = y i) :
    offDR xs b p (offW b p) m y = offVal xs p y := by
  apply offEither
  intro i hi
  by_cases z : b i = 0
  · exact Or.inr (h i hi z)
  · left
    rw [offReweight]
    simp [offSeen,z]

/-!
# 53. Two errors measured together

The product formula says the errors of two fitted objects interact. In practice each team may supply a single error budget for its model, with no agreement on where its errors are large. An analyst who sees only these budgets needs a worst-case bound that does not depend on the alignment of the errors.

We use the Euclidean pairing on the list of cells. Its first input will be the discrepancy in masses, already multiplied by behavior probabilities where necessary. Its second input will be the prediction residual. Consequently the geometry here is unweighted counting on cells. Replacing the discrepancy by an error in probability ratios without changing the geometry would give a different statement.
-/

def offSq (xs : List I) (f : I → Rat) :=
  offVal xs f f

/-!
**Lemma 53.1 · Energy has a sign.** The self-pairing of any rational table on the list is nonnegative.

**Proof.** Every entry squared is nonnegative. For a negative entry, negate it in both factors before multiplying. Sum the comparisons with zero.
-/

theorem offPos (xs : List I) (f : I → Rat) :
    0 ≤ offSq xs f := by
  rw [← offZero xs]
  apply offLe
  intro i _
  by_cases h : 0 ≤ f i
  · exact Rat.mul_nonneg h h
  · have g : 0 ≤ -f i := by grind
    have := Rat.mul_nonneg g g
    grind

/-!
**Exercise 53.2 · Exchange the teams.** Prove that the cross reading is invariant under exchanging the mass and payoff functions. Explain why the operation requires signed weights in general.

**Solution.** Each product commutes. A residual can be negative and need not sum to one, so making it the first input would be ill-typed for an interface restricted to probability laws.
-/

theorem offSym (xs : List I) (f g : I → Rat) :
    offVal xs f g = offVal xs g f := by
  apply offEq
  intro i _
  exact Rat.mul_comm _ _

/-!
## Mixing the discrepancies

Imagine scaling the mass error by a and subtracting b times the prediction error at every row. The remaining energy is observable if the errors themselves are known. Even when they are unknown, its nonnegativity puts a constraint on the cross term. The coefficients can be chosen after viewing the three aggregate readings.

**Proposition 53.3 · A quadratic experiment.** The energy of a times f minus b times g is a squared times the energy of f plus b squared times the energy of g minus twice ab times the cross reading.

**Proof.** Proceed by induction along the list. Expand the head square. Use the induction hypothesis for the remaining square total and regroup the three sums by coefficient.
-/

theorem offExpand (xs : List I) (f g : I → Rat)
    (a b : Rat) :
    offSq xs (fun i => a*f i - b*g i) =
      a^2 * offSq xs f + b^2 * offSq xs g -
        2*a*b*offVal xs f g := by
  unfold offSq offVal
  induction xs <;> simp only [offSum] <;> grind

/-!
**Exercise 53.4 · A certificate requiring no division.** Deduce that twice the cross reading lies between the negative and positive sums of the two energies.

**Solution.** Choose one and one in the quadratic experiment to get the upper bound. Change the second coefficient to minus one for the lower bound. In each case move the cross term to the opposite side of the nonnegative square inequality.
-/

theorem offEnergy (xs : List I) (f g : I → Rat) :
    -(offSq xs f + offSq xs g) ≤ 2 * offVal xs f g ∧
    2 * offVal xs f g ≤ offSq xs f + offSq xs g := by
  have h (b : Rat) := offPos xs (fun i => 1*f i - b*g i)
  have u := h 1
  have v := h (-1)
  rw [offExpand] at u v
  grind

/-!
# 54. A sharp product budget

A small error in either component ought to help even if the other component is poorly estimated. The sum bound cannot fully capture this effect. A product bound can. We will prove it with rational arithmetic, avoiding a square root and any need for a completeness assumption on the scalars.

Denote the first energy by A, the second by B and the cross reading by D. The difficult case for a proof that divides by A is A equal to zero. We deal with that case before using a positive multiplier. This detail is mathematically useful. It describes a perfect fit on the support even if there are unlisted cells with substantial errors.

**Lemma 54.1 · A null fit has zero cross reading.** If the first energy on the list vanishes, then its cross reading with any table vanishes.

**Proof.** Induct on the list. The head square and the tail energy are nonnegative. Their sum can vanish only if both vanish. The head itself is then zero and the induction hypothesis handles the tail.
-/

theorem offAnnihilate (xs : List I) (f g : I → Rat)
    (h : offSq xs f = 0) : offVal xs f g = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i * f i + offSq xs f = 0 at h
    have u := offPos xs f
    have v : 0 ≤ f i * f i := by
      have k := offPos [i] f
      simp only [offSq,offVal,offSum] at k
      grind
    have z := ih (by grind)
    have k : f i = 0 := by
      by_cases s : f i = 0
      · exact s
      · have d : f i * f i = 0 := by grind
        have := congrArg (fun t => t / f i) d
        have e := Rat.mul_div_cancel (a := f i) s
        grind
    change f i * g i + offVal xs f g = 0
    rw [z,k]
    grind

/-!
**Exercise 54.2 · The cost of projecting.** Compute the energy of D times f minus A times g. Express it as A times the difference between AB and D squared.

**Solution.** Use the quadratic experiment and replace the first energy and cross reading by their names. The positive first-square term and the mixed term combine to give minus A times D squared.
-/

theorem offProj (xs : List I) (f g : I → Rat) :
    let a := offSq xs f
    let d := offVal xs f g
    offSq xs (fun i => d*f i - a*g i) =
      a * (a * offSq xs g - d^2) := by
  dsimp only
  rw [offExpand]
  grind

/-!
**Theorem 54.3 · Cauchy and Schwarz on the log.** The square of the cross reading is bounded by the product of the energies.

**Proof.** If A vanishes, the cross reading vanishes. Otherwise A is positive. The energy in the preceding exercise is nonnegative. Cancel A from the comparison with zero and rearrange.
-/

theorem offCS (xs : List I) (f g : I → Rat) :
    (offVal xs f g)^2 ≤ offSq xs f * offSq xs g := by
  by_cases z : offSq xs f = 0
  · rw [offAnnihilate xs f g z, z]
    grind
  have hp := offPos xs f
  have u := offProj xs f g
  dsimp only at u
  have h := offPos xs
    (fun i => offVal xs f g*f i - offSq xs f*g i)
  rw [u] at h
  apply Rat.le_of_mul_le_mul_left _ (show 0 < offSq xs f
    by grind)
  grind

/-!
**Exercise 54.4 · A sharp error guarantee.** Bound the squared error in the corrected population reading by the product of the mass-error and residual energies. Show that the underlying product inequality is attained by equal error tables.

**Solution.** Substitute the factored error and apply the cross bound. If the two input tables coincide, the cross reading is their common energy, and its square is the product of the two energies.
-/

theorem offDRBound (xs : List I) (b p w m y : I → Rat) :
    let d := fun i => b i * w i - p i
    let r := fun i => y i - m i
    (offDR xs b p w m y - offVal xs p y)^2 ≤
      offSq xs d * offSq xs r ∧
    (offVal xs r r)^2 = offSq xs r * offSq xs r := by
  dsimp only
  rw [offProduct]
  exact ⟨offCS xs _ _, by unfold offSq; grind⟩

/-!
# 55. A box of possible returns

Now set aside the simulator. Suppose instead that auditors specify lower and upper bounds on the return of each episode. On well-documented cells the two entries may agree. On a missing route they may be far apart. We allow each unknown return to take any rational value in its interval independently of the others.

The last word matters. Two episodes may share a hidden physical parameter. If the auditor knows such a constraint, the box may contain worlds that the parameter cannot produce. Our upper and lower certificates will remain valid on a smaller set, but their claimed attainability will use the full box.
-/

structure OffBox (I : Type) where
  lo : I → Rat
  hi : I → Rat
  ok : ∀ i, lo i ≤ hi i

def OffFits (r : OffBox I) (y : I → Rat) :=
  ∀ i, r.lo i ≤ y i ∧ y i ≤ r.hi i

def offMix (a : Rat) (x y : I → Rat) (i : I) :=
  (1-a)*x i + a*y i

/-!
**Lemma 55.1 · Two admissible worlds.** The tables of lower and upper endpoints both fit the box.

**Proof.** At each cell one inequality is equality and the other is the consistency condition supplied with the box.
-/

theorem offEnds (r : OffBox I) :
    OffFits r r.lo ∧ OffFits r r.hi :=
  ⟨fun i => ⟨Rat.le_refl,r.ok i⟩,
   fun i => ⟨r.ok i,Rat.le_refl⟩⟩

/-!
**Exercise 55.2 · A fixed cell.** If the bounds coincide at an index, prove that any two admissible worlds agree there.

**Solution.** Each payoff is squeezed between the same number twice. Transitivity and antisymmetry force agreement.
-/

theorem offFixed (r : OffBox I) (x y : I → Rat)
    (hx : OffFits r x) (hy : OffFits r y) (i : I)
    (e : r.lo i = r.hi i) : x i = y i := by
  have := hx i
  have := hy i
  grind

/-!
## Interpolation

A pair of feasible endpoints describes more than two scenarios. Use one common mixing fraction at every cell. This supplies an entire family of intermediate worlds even when the coordinates have different ranges. The fraction used to describe a possible world has a different interpretation from the fraction used later to randomize a policy.

**Proposition 55.3 · Convexity of the uncertainty set.** A mixture of two admissible worlds, with rational fraction a between zero and one, fits the box.

**Proof.** At each coordinate multiply the first pair of inequalities by one minus a and the second pair by a. These factors are nonnegative. Add corresponding sides and use their sum of one to recover each endpoint.
-/

theorem offFitsMix (r : OffBox I) (x y : I → Rat)
    (hx : OffFits r x) (hy : OffFits r y)
    (a : Rat) (h : 0 ≤ a) (k : a ≤ 1) :
    OffFits r (offMix a x y) := by
  intro i
  have l : 0 ≤ 1-a := by grind
  have p := Rat.mul_le_mul_of_nonneg_left (hx i).1 l
  have q := Rat.mul_le_mul_of_nonneg_left (hx i).2 l
  have u := Rat.mul_le_mul_of_nonneg_left (hy i).1 h
  have v := Rat.mul_le_mul_of_nonneg_left (hy i).2 h
  unfold offMix
  grind

/-!
**Exercise 55.4 · Interpolate the readings.** Show that the value of the mixed world equals the corresponding mixture of the two values. Allow a signed law and any rational fraction.

**Solution.** Distribute each mass over the two terms in its cell. Inductively collect the two tail readings with their respective coefficients. The identity is algebraic and needs no bounds on the fraction.
-/

theorem offAffine (xs : List I) (p x y : I → Rat)
    (a : Rat) :
    offVal xs p (offMix a x y) =
      (1-a)*offVal xs p x + a*offVal xs p y := by
  unfold offVal offMix
  induction xs <;> simp only [offSum] <;> grind

/-!
# 56. The least favorable completion

For a new law p and an old law q the advantage of switching is a single signed reading with coefficient d equal to p minus q. An adversary seeking to minimize the advantage will depress rewards on trips used more often by the new policy. Where the old policy has greater mass, increasing rewards makes switching look worse.

**Figure 56 · A sign-selected corner.** For positive first coefficient and negative second coefficient, the upper left corner minimizes the gain and the lower right maximizes it.

This suggests two opposite corners of the box. Assign a low reward at a nonnegative coefficient for the minimizing corner and a high reward there for the maximizing corner. Interchange the choices at negative coefficients. If a coefficient vanishes both choices give the same contribution. We keep a definite convention for that case so that the witnesses are executable.
-/

def offBad (r : OffBox I) (d : I → Rat) (i : I) :=
  if 0 ≤ d i then r.lo i else r.hi i

def offGood (r : OffBox I) (d : I → Rat) (i : I) :=
  if 0 ≤ d i then r.hi i else r.lo i

/-!
**Lemma 56.1 · The two adversaries are feasible.** For every coefficient table d, both corners selected by its signs fit the original box.

**Proof.** Fix a cell. Both selected entries are endpoints. Use the ordering built into the box for the nontrivial comparison, irrespective of the sign.
-/

theorem offCorners (r : OffBox I) (d : I → Rat) :
    OffFits r (offBad r d) ∧ OffFits r (offGood r d) := by
  constructor <;> intro i <;> have := r.ok i
  · unfold offBad
    split <;> grind
  · unfold offGood
    split <;> grind

/-!
**Exercise 56.2 · A negative coefficient.** Given x between l and h and a nonpositive coefficient t, bound tx from below by th and from above by tl.

**Solution.** Multiply the original inequalities by the nonnegative number minus t. Move the negative signs to the other sides.
-/

theorem offReverse (l x h t : Rat)
    (a : l ≤ x) (b : x ≤ h) (c : t ≤ 0) :
    t*h ≤ t*x ∧ t*x ≤ t*l := by
  have u : 0 ≤ -t := by grind
  have := Rat.mul_le_mul_of_nonneg_left a u
  have := Rat.mul_le_mul_of_nonneg_left b u
  grind

/-!
**Theorem 56.3 · The cell interval.** In every admissible world the signed contribution of any cell lies between the contributions of the bad and good corners in that order.

**Proof.** If the coefficient is nonnegative multiply the bounds of the cell by that coefficient. Otherwise apply the reversed inequality. The sign test in the corner definitions makes the results coincide with the desired bounds.
-/

theorem offCell (r : OffBox I) (d y : I → Rat)
    (hy : OffFits r y) (i : I) :
    d i * offBad r d i ≤ d i * y i ∧
    d i * y i ≤ d i * offGood r d i := by
  unfold offBad offGood
  split
  · next h =>
    exact ⟨Rat.mul_le_mul_of_nonneg_left (hy i).1 h,
           Rat.mul_le_mul_of_nonneg_left (hy i).2 h⟩
  · exact offReverse _ _ _ _ (hy i).1 (hy i).2 (by grind)

/-!
**Exercise 56.4 · One corner for the entire log.** Prove the corresponding pair of inequalities for the signed values summed over the list.

**Solution.** Use the two halves of the cell interval separately in the comparison of totals. Even if a cell occurs twice, the same sign rule works at both occurrences.
-/

theorem offBracket (xs : List I) (r : OffBox I)
    (d y : I → Rat) (h : OffFits r y) :
    offVal xs d (offBad r d) ≤ offVal xs d y ∧
    offVal xs d y ≤ offVal xs d (offGood r d) :=
  ⟨offLe xs _ _ (fun i _ => (offCell r d y h i).1),
   offLe xs _ _ (fun i _ => (offCell r d y h i).2)⟩

/-!
# 57. Identification without individual values

For two dispatch rules the business decision is whether the new one is better. There are three useful questions. Is its gain always nonnegative? Is the gain exactly known? How large an interval remains if the gain is uncertain? They do not have the same answer.

Denote by L and U the readings at the two sign corners. Saying that these endpoints are sharp commits us to producing an actual world for each. We will also show that the rational interval between them contains no unattainable gain. This stronger conclusion uses interpolation, whereas the decision about safety needs just one corner.
-/

def offLow (xs : List I) (r : OffBox I) (d : I → Rat) :=
  offVal xs d (offBad r d)

def offHigh (xs : List I) (r : OffBox I) (d : I → Rat) :=
  offVal xs d (offGood r d)

/-!
**Proposition 57.1 · A test for safe replacement.** Every admissible gain is nonnegative if and only if the lower endpoint is nonnegative.

**Proof.** Apply a universal safety guarantee to the bad corner to obtain necessity. Conversely, the bad corner bounds every possible gain from below, so its nonnegativity suffices.
-/

theorem offSafe (xs : List I) (r : OffBox I)
    (d : I → Rat) :
    (∀ y, OffFits r y → 0 ≤ offVal xs d y) ↔
      0 ≤ offLow xs r d := by
  constructor
  · exact fun h => h _ (offCorners r d).1
  · exact fun h y hy =>
      Rat.le_trans h (offBracket xs r d y hy).1

/-!
**Exercise 57.2 · A mixing fraction.** For rational numbers l strictly below u and z in their closed interval, prove that a equal to the ratio of z minus l to u minus l lies in the unit interval and interpolates z.

**Solution.** The denominator is positive. Multiply the proposed bounds by it and cancel to obtain the original interval comparisons. Expand the interpolation and cancel once more.
-/

theorem offFraction (l u z : Rat)
    (k : l < u) (h : l ≤ z) (j : z ≤ u) :
    let a := (z-l)/(u-l)
    0 ≤ a ∧ a ≤ 1 ∧ (1-a)*l + a*u = z := by
  have p : 0 < u-l := by grind
  have t := Rat.div_mul_cancel (a := z-l)
    (show u-l ≠ 0 by grind)
  dsimp only
  refine ⟨?_,?_,by grind⟩ <;>
    apply Rat.le_of_mul_le_mul_left _ p <;> grind

/-!
**Theorem 57.3 · The exact identified set.** A rational gain z is attained in an admissible world if and only if it lies between L and U, including the endpoints.

**Proof.** One direction follows from the bracket. If L equals U the bad corner suffices. Otherwise the assumed interval membership forces L below U. Interpolate the two feasible corners using the fraction from the exercise. The interpolated world fits and its reading equals z.
-/

theorem offSet (xs : List I) (r : OffBox I)
    (d : I → Rat) (z : Rat) :
    (∃ y, OffFits r y ∧ offVal xs d y = z) ↔
      offLow xs r d ≤ z ∧ z ≤ offHigh xs r d := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact offBracket xs r d y h
  · rintro ⟨l,u⟩
    obtain ⟨a,b⟩ := offCorners r d
    by_cases e : offLow xs r d = offHigh xs r d
    · exact ⟨_,a,show offLow xs r d = z by grind⟩
    have t := offFraction _ _ z (by
      show offLow xs r d < offHigh xs r d
      grind) l u
    refine ⟨_,offFitsMix r _ _ a b _ t.1 t.2.1,?_⟩
    rw [offAffine]
    exact t.2.2

/-!
**Exercise 57.4 · When uncertainty cancels.** Suppose each listed cell has either zero contrast or coincident bounds. Show that every two admissible worlds give the same contrast reading.

**Solution.** At a zero contrast both products vanish. At a fixed cell the worlds agree. Use equality of sums. In particular, a common uncertain contribution can be large without affecting a choice between policies.
-/

theorem offCancel (xs : List I) (r : OffBox I)
    (d x y : I → Rat) (hx : OffFits r x) (hy : OffFits r y)
    (h : ∀ i ∈ xs, d i = 0 ∨ r.lo i = r.hi i) :
    offVal xs d x = offVal xs d y := by
  apply offEq
  intro i hi
  rcases h i hi with a | a
  · rw [a]
    grind
  · rw [offFixed r x y hx hy i a]

/-!
# 58. A shared source of uncertainty

Consider three possible trips. The first stays at the depot, the second crosses the river and the third uses the ring road. Staying has return zero, the ring road has return one and the river trip has unknown return z between zero and one. Both policies use the river for half the episodes. The old policy allocates its other half to the depot. The new one chooses the ring road instead.

**Figure 58 · A common unknown.** The two values increase together. At the same river return the vertical separation stays one half.

An analyst reports separate value intervals for the two policies. Taking the worst new value and subtracting the best old value seems prudent. The trouble is that the two endpoints may require different values of the same unknown. There is only one river in this experiment.
-/

inductive OffTrip
  | depot | river | ring

def offTrips := [OffTrip.depot, .river, .ring]

def offRoute (z : Rat) : OffTrip → Rat
  | .depot => 0
  | .river => z
  | .ring => 1

def offBase : OffTrip → Rat
  | .ring => 0
  | _ => 1/2

def offNext : OffTrip → Rat
  | .depot => 0
  | _ => 1/2

/-!
**Lemma 58.1 · Two policy values.** For any rational river return z, the old value is z divided by two and the new value is z divided by two plus one half.

**Proof.** Expand the three cells. The depot term always vanishes. The ring term is zero for the old rule and one half for the new one. Both river terms equal z divided by two.
-/

theorem offRoutes (z : Rat) :
    offVal offTrips offBase (offRoute z) = z/2 ∧
    offVal offTrips offNext (offRoute z) = z/2 + 1/2 := by
  simp only [offVal,offTrips,offSum,offBase,offNext,offRoute]
  grind

/-!
**Exercise 58.2 · Two worlds for each policy.** Show that changing z from zero to one increases the value of each rule by exactly one half.

**Solution.** Subtract the readings furnished by the preceding lemma. The ring contribution cancels when the same rule is compared across worlds.
-/

theorem offMove :
    offVal offTrips offBase (offRoute 1) -
      offVal offTrips offBase (offRoute 0) = 1/2 ∧
    offVal offTrips offNext (offRoute 1) -
      offVal offTrips offNext (offRoute 0) = 1/2 := by
  have := offRoutes 0
  have := offRoutes 1
  grind

/-!
**Proposition 58.3 · A point-identified gain.** The gain in the same world is exactly one half for every rational z.

**Proof.** Subtract the two exact values with the same argument. The common river component vanishes. Thus an observer could establish the strict improvement without measuring the river trip.
-/

theorem offOneWorld (z : Rat) :
    offVal offTrips offNext (offRoute z) -
      offVal offTrips offBase (offRoute z) = 1/2 := by
  have := offRoutes z
  grind

/-!
**Exercise 58.4 · What separate pessimism misses.** Show that comparing the new rule at z equal to zero with the old at z equal to one gives a difference of zero. Can a common z give that difference?

**Solution.** The two selected levels are each one half. Their difference is zero but the shared-world gain is always one half, which excludes zero.
-/

theorem offSeparate :
    offVal offTrips offNext (offRoute 0) -
      offVal offTrips offBase (offRoute 1) = 0 ∧
    ∀ z, offVal offTrips offNext (offRoute z) -
      offVal offTrips offBase (offRoute z) ≠ 0 := by
  constructor
  · have := offRoutes 0
    have := offRoutes 1
    grind
  · intro z
    rw [offOneWorld]
    grind

/-!
# 59. Randomize before the episode

Suppose now that the contrast can have either sign. Management has to choose before the missing returns can be measured. It may commit to the old policy, commit to the new one, or choose a policy by an independent coin toss at the start of an episode. Once selected, that policy controls every action in the episode.

The timing of the coin is essential. A coin at every state would permit paths following neither rule consistently. A coin at the start mixes their laws on complete episodes. Let a be the probability of using the new policy. With old value V and new value V plus z we will measure regret against whichever of the two policies is better in the actual world.

**Lemma 59.1 · Episode-level mixing.** Giving the episode law of the new policy weight a and the old law weight one minus a yields the same mixture of their values against any common return table.

**Proof.** Exchange law and payoff in the pairing. Use the earlier interpolation identity on the second input and exchange the inputs back. The proof works for any rational a, with a probability interpretation on the unit interval.
-/

theorem offDeploy (xs : List I) (q p y : I → Rat)
    (a : Rat) :
    offVal xs (offMix a q p) y =
      (1-a)*offVal xs q y + a*offVal xs p y := by
  rw [offSym, offAffine, offSym xs y q, offSym xs y p]

/-!
**Exercise 59.2 · The two lost opportunities.** Express the old value minus the mixed value as minus a times the gain z. Express the new value minus the mixed value as (1 − a)z.

**Solution.** Write the mixed value as V plus az by expansion. Subtract it from each fixed value separately. The common baseline disappears in both comparisons.
-/

theorem offOpportunities (v z a : Rat) :
    let m := (1-a)*v + a*(v+z)
    v-m = -a*z ∧ v+z-m = (1-a)*z := by
  dsimp only
  grind

/-!
## A certificate for all worlds

Rather than picking one comparator in advance we require both lost opportunities to be at most a declared budget e. At a given z one comparison may be negative, which is harmless. We will require the comparisons for every z in a specified interval. The admissibility of a as a probability is kept separate from this predicate.
-/

def OffCert (l u a e : Rat) :=
  ∀ z, l ≤ z → z ≤ u → -a*z ≤ e ∧ (1-a)*z ≤ e

/-!
**Theorem 59.3 · Two endpoint checks suffice.** For an ordered interval and a valid probability a, the budget certificate holds if and only if minus a times l and (1 − a)u are each at most the budget.

**Proof.** Necessity follows by testing the lower endpoint against the old rule and the upper against the new one. For sufficiency multiply the lower interval inequality by a and the upper by one minus a. Their signs give the required comparisons.
-/

theorem offTests (l u a e : Rat) (h : l ≤ u)
    (ha : 0 ≤ a) (ka : a ≤ 1) :
    OffCert l u a e ↔ -a*l ≤ e ∧ (1-a)*u ≤ e := by
  constructor
  · intro t
    exact ⟨(t l Rat.le_refl h).1, (t u h Rat.le_refl).2⟩
  · rintro ⟨p,q⟩ z x y
    have := Rat.mul_le_mul_of_nonneg_left x ha
    have := Rat.mul_le_mul_of_nonneg_left y
      (show 0 ≤ 1-a by grind)
    grind

/-!
**Exercise 59.4 · Budget zero under dominance.** If every gain is nonnegative, verify zero regret by always choosing the new rule. If every gain is nonpositive, verify zero regret by keeping the old one.

**Solution.** Substitute probabilities one and zero respectively. In each case the chosen comparator has loss zero and the other has a nonpositive loss throughout the interval.
-/

theorem offDominant (l u : Rat) :
    (0 ≤ l → OffCert l u 1 0) ∧
    (u ≤ 0 → OffCert l u 0 0) := by
  unfold OffCert
  constructor <;> intro h z x y <;> grind

/-!
# 60. Balancing the worst losses

Write the lower gain as minus d and the upper as u, where d and u are nonnegative. Think of d as the downside and u as the upside of a switch. The endpoint losses now have an especially simple interpretation. With probability a the team bears the downside d. With probability one minus a it forgoes the upside u.

**Figure 60 · The balancing coin.** As the deployment probability increases, the downside loss rises and the missed upside falls. The intersection minimizes the larger loss.

Start with positive total spread. One of the two endpoints may be zero. A candidate coin can be obtained by equating the two losses, but a candidate alone is not a minimax theorem. We will prove a matching bound that every proposed budget must pass. The bound also suggests a distribution for an adversary choosing which endpoint to reveal.
-/

def offCoin (d u : Rat) := u/(d+u)
def offPrice (d u : Rat) := offCoin d u * d

/-!
**Lemma 60.1 · The balancing coin is legal.** If d and u are nonnegative and their sum is positive, the coin u/(d + u) belongs to the unit interval.

**Proof.** The numerator lies between zero and the positive denominator. Cancel that denominator after multiplying through both comparisons. Equivalently use the interpolation fraction for u on the interval from zero to d plus u.
-/

theorem offLegal (d u : Rat) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : 0 < d+u) :
    0 ≤ offCoin d u ∧ offCoin d u ≤ 1 := by
  have t := offFraction 0 (d+u) u h hu (by grind)
  unfold offCoin
  have v : u-0 = u := by grind
  have w : d+u-0 = d+u := by grind
  dsimp only at t
  rw [v,w] at t
  exact ⟨t.1,t.2.1⟩

/-!
**Exercise 60.2 · Equalize and clear.** Prove that the two endpoint losses of the balancing coin are equal to its price, and that multiplying this price by the spread gives du.

**Solution.** The coin times the spread is u. Move the coin times u to the opposite side to obtain equality of losses. Multiply the original identity by d for the price equation.
-/

theorem offBalance (d u : Rat) (h : 0 < d+u) :
    (1-offCoin d u)*u = offPrice d u ∧
    (d+u)*offPrice d u = d*u := by
  have t : offCoin d u * (d+u) = u :=
    Rat.div_mul_cancel (by grind)
  unfold offPrice
  grind

/-!
**Proposition 60.3 · A feasible price.** Under the same sign and positive spread conditions, the balancing coin satisfies the all-world certificate at its price.

**Proof.** Apply the endpoint test with the legal probability. The downside loss is the price by definition. The upside loss is equal to it by the balancing equation.
-/

theorem offUpper (d u : Rat) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : 0 < d+u) :
    OffCert (-d) u (offCoin d u) (offPrice d u) := by
  obtain ⟨a,b⟩ := offLegal d u hd hu h
  apply (offTests _ _ _ _ (by grind) a b).2
  exact ⟨by unfold offPrice; grind,
    by rw [(offBalance d u h).1]; exact Rat.le_refl⟩

/-!
**Exercise 60.4 · The adversary's weights.** Show that u times the loss at the negative endpoint plus d times the loss at the positive endpoint is du, for any coin a. Interpret the coefficients when both endpoints have positive magnitude.

**Solution.** Expand the two terms. The contributions containing a cancel. After division by the total spread the coefficients become probabilities on the endpoints, with higher weight on the negative endpoint when the positive opportunity is larger.
-/

theorem offAdversary (d u a : Rat) :
    u*(-a*(-d)) + d*((1-a)*u) = d*u ∧
    (0 < d → 0 < u →
      0 < u/(d+u) ∧ 0 < d/(d+u) ∧
      u/(d+u) + d/(d+u) = 1 ∧
      (d < u ↔ d/(d+u) < u/(d+u)) ∧
      u/(d+u)*(-a*(-d)) + d/(d+u)*((1-a)*u) = offPrice d u) := by
  refine ⟨by grind, ?_⟩
  intro hd hu
  have h : 0 < d+u := by grind
  have p : u/(d+u)*(d+u) = u := Rat.div_mul_cancel (by grind)
  have q : d/(d+u)*(d+u) = d := Rat.div_mul_cancel (by grind)
  have r := (offBalance d u h).2
  have clear (x y : Rat) (e : x*(d+u) = y*(d+u)) : x = y := by
    have f := Rat.le_of_mul_le_mul_right (a := x) (b := y)
      (by rw [e]; exact Rat.le_refl) h
    have g := Rat.le_of_mul_le_mul_right (a := y) (b := x)
      (by rw [e]; exact Rat.le_refl) h
    grind
  refine ⟨(Rat.lt_div_iff h).2 (by grind),
    (Rat.lt_div_iff h).2 (by grind), clear _ _ (by grind),
    ?_, clear _ _ (by grind)⟩
  rw [← Rat.mul_lt_mul_right h (a := d/(d+u)) (b := u/(d+u)), q, p]

/-!
# 61. A minimax theorem for switching

The policy designer has exhibited a coin and a budget. Another designer may choose a different coin after inspecting the entire observed table. Can the extra ingenuity buy a smaller guarantee? The answer will follow from the same two endpoint worlds even if the designer never used an interval model in constructing the proposal.

Our claim concerns the expected return of an episode after randomization. A guarantee on the worst realized reward after seeing the coin would be a different game. Here the adversary knows the proposed probability but must pick a single return table shared by the two policies before seeing the coin.

**Theorem 61.1 · The unavoidable price.** If d and u are nonnegative with positive sum and any proposed fraction a passes both regret tests throughout the interval from minus d to u at budget e, then the price of the balancing coin is at most e.

**Proof.** Test at each endpoint. Multiply the old-comparator inequality by u and the new-comparator inequality by d and add. The adversary identity makes the left side du. This is the spread times the balancing price. Cancel the strictly positive spread.
-/

theorem offLower (d u a e : Rat)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (h : 0 < d+u)
    (t : OffCert (-d) u a e) :
    offPrice d u ≤ e := by
  have p := (t (-d) Rat.le_refl (by grind)).1
  have q := (t u (by grind) Rat.le_refl).2
  have f := Rat.mul_le_mul_of_nonneg_left p hu
  have g := Rat.mul_le_mul_of_nonneg_left q hd
  have v := (offAdversary d u a).1
  have w := (offBalance d u h).2
  apply Rat.le_of_mul_le_mul_left _ h
  grind

/-!
**Exercise 61.2 · Uniqueness in the interior.** When d and u are both positive show that any fraction attaining the balancing price must equal the balancing coin.

**Solution.** At the lower endpoint the fraction times d is at most the price. Cancel d to bound it above by the balancing coin. At the upper endpoint compare the two complementary probabilities times u and cancel u to bound the fraction from below.
-/

theorem offUnique (d u a : Rat) (hd : 0 < d) (hu : 0 < u)
    (t : OffCert (-d) u a (offPrice d u)) :
    a = offCoin d u := by
  have p := (t (-d) Rat.le_refl (by grind)).1
  have q := (t u (by grind) Rat.le_refl).2
  have z := (offBalance d u (by grind)).1
  have k : a ≤ offCoin d u := by
    apply Rat.le_of_mul_le_mul_left _ hd
    unfold offPrice at p
    grind
  have j : 1-a ≤ 1-offCoin d u := by
    apply Rat.le_of_mul_le_mul_left _ hu
    grind
  grind

/-!
## From intervals back to actual worlds

A guarantee against a convenient outer approximation can be unnecessarily expensive. We can now check whether our game is genuinely the original one. For a contrast d on the episode list define a certificate that tests admissible worlds directly. This definition makes no mention of numerical endpoints.
-/

def OffWorlds (xs : List I) (r : OffBox I)
    (d : I → Rat) (a e : Rat) :=
  ∀ y, OffFits r y →
    -a * offVal xs d y ≤ e ∧ (1-a) * offVal xs d y ≤ e

/-!
**Theorem 61.3 · Exact reduction of the game.** The world certificate holds if and only if the interval certificate holds with the two sign-corner endpoints, for any rational fraction and budget.

**Proof.** For the forward implication pick an arbitrary gain in the interval and use the identified-set theorem to recover a feasible world with exactly this gain. Apply the world guarantee. Conversely the bracket places every feasible world in the interval.
-/

theorem offGame (xs : List I) (r : OffBox I)
    (d : I → Rat) (a e : Rat) :
    OffWorlds xs r d a e ↔
      OffCert (offLow xs r d) (offHigh xs r d) a e := by
  constructor
  · intro h z l u
    obtain ⟨y,hy,rfl⟩ := (offSet xs r d z).2 ⟨l,u⟩
    exact h y hy
  · intro h y hy
    have t := offBracket xs r d y hy
    exact h _ t.1 t.2

/-!
**Exercise 61.4 · The collapsed game.** If the gain interval contains only zero, characterize all feasible budgets at any fraction. Why omit this case from the quotient formula?

**Solution.** Testing zero forces the budget to be nonnegative and is also sufficient. The spread is zero, so the cancellation proving the quotient formula would be invalid. Every legal coin is optimal.
-/

theorem offCollapsed (a e : Rat) :
    OffCert 0 0 a e ↔ 0 ≤ e := by
  constructor
  · intro h
    have := h 0 Rat.le_refl Rat.le_refl
    grind
  · intro h z l u
    have k : z = 0 := by grind
    rw [k]
    grind

/-!
# 62. The best deployment against an entire box

Look back at the dispatch problem. The operator knows two laws on a finite list of episodes and a box of jointly possible returns. The policy choice is made before an episode. We can give the operator an executable decision together with a lower bound that no other independent coin can beat. No optimization solver is hidden in this last step.

Take the signed contrast of the new law against the old and evaluate the sign corners. When they straddle zero strictly, let d be the magnitude of the negative reading and u the positive reading. When either side is absent use the dominance rule instead. We first transport the two generic bounds separately and then make the choice unconditional.

**Lemma 62.1 · Feasibility on actual episodes.** If the lower and upper corner readings are minus d and u with d and u positive, the balancing coin gives a world certificate at its price.

**Proof.** Pass to the interval game. Rewrite its endpoints with the two supplied readings and invoke the feasible price result.
-/

theorem offPossible (xs : List I) (r : OffBox I)
    (f : I → Rat) (d u : Rat)
    (l : offLow xs r f = -d) (k : offHigh xs r f = u)
    (hd : 0 < d) (hu : 0 < u) :
    OffWorlds xs r f (offCoin d u) (offPrice d u) := by
  rw [offGame,l,k]
  exact offUpper d u (by grind) (by grind) (by grind)

/-!
**Exercise 62.2 · No cheaper budget in the box.** Under the same assumptions prove that every world certificate, for any proposed coin, has budget at least the balancing price.

**Solution.** Use the other direction of the game equivalence to obtain the full interval guarantee. Substitute the corner readings and apply the lower bound.
-/

theorem offNecessary (xs : List I) (r : OffBox I)
    (f : I → Rat) (d u a e : Rat)
    (l : offLow xs r f = -d) (k : offHigh xs r f = u)
    (hd : 0 < d) (hu : 0 < u)
    (h : OffWorlds xs r f a e) : offPrice d u ≤ e := by
  rw [offGame,l,k] at h
  exact offLower d u a e (by grind) (by grind) (by grind) h

/-!
**Exercise 62.3 · A budget cannot be negative.** For an arbitrary box and legal coin prove that a valid world certificate has nonnegative budget.

**Solution.** There is at least one admissible world, for instance the lower table. If its gain is nonnegative, the new-comparator loss is nonnegative. Otherwise the old-comparator loss is nonnegative. In both cases the budget dominates that loss.
-/

theorem offPositiveBudget (xs : List I) (r : OffBox I)
    (d : I → Rat) (a e : Rat) (ha : 0 ≤ a) (ka : a ≤ 1)
    (h : OffWorlds xs r d a e) : 0 ≤ e := by
  obtain ⟨p,q⟩ := h _ (offEnds r).1
  by_cases z : 0 ≤ offVal xs d r.lo
  · exact Rat.le_trans
      (Rat.mul_nonneg (by grind) z) q
  · have := Rat.mul_nonneg ha
      (show 0 ≤ -offVal xs d r.lo by grind)
    grind

/-!
## An implementation with a tie convention

The pair returned below stores the deployment probability and certified budget in that order. When the gain is identically zero it chooses the new rule. A different convention could favor keeping the old one to reduce operational turnover. A turnover cost included in the payoff itself would change the gain table.
-/

def offPick (l u : Rat) : Rat × Rat :=
  if 0 ≤ l then (1,0)
  else if u ≤ 0 then (0,0)
  else (offCoin (-l) u, offPrice (-l) u)

/-!
**Theorem 62.4 · Minimax deployment.** For every list, box and contrast the returned probability is legal and its budget is valid in every admissible world. Every other legal probability with a valid budget pays at least this budget.

**Proof.** In the nonnegative and nonpositive branches choose the corresponding pure rule. Dominance proves feasibility and the preceding exercise proves optimality. In the remaining branch both magnitudes are positive. Use the balancing coin and the two transfer results.
-/

theorem offMinimax (xs : List I) (r : OffBox I)
    (d : I → Rat) :
    let m := offPick (offLow xs r d) (offHigh xs r d)
    0 ≤ m.1 ∧ m.1 ≤ 1 ∧ OffWorlds xs r d m.1 m.2 ∧
      ∀ a e, 0 ≤ a → a ≤ 1 →
        OffWorlds xs r d a e → m.2 ≤ e := by
  have p := offDominant (offLow xs r d) (offHigh xs r d)
  have k := offPositiveBudget xs r d
  dsimp only [offPick]
  split
  · next h =>
    exact ⟨by grind,by grind,(offGame ..).2 (p.1 h),k⟩
  · split
    · next h =>
      exact ⟨by grind,by grind,(offGame ..).2 (p.2 h),k⟩
    · let b := -offLow xs r d
      let u := offHigh xs r d
      have hb : 0 < b := by unfold b; grind
      have hu : 0 < u := by unfold u; grind
      have eq : offLow xs r d = -b := by unfold b; grind
      have j := offLegal b u (by grind) (by grind) (by grind)
      exact ⟨j.1,j.2,offPossible xs r d b u eq rfl hb hu,
        fun a e _ _ => offNecessary xs r d b u a e
          eq rfl hb hu⟩

/-!
# 63. How much can one measurement buy?

A manager has two unknown route returns and enough time to measure one of them before rollout. Which one should she measure? A feature can look important because its value has a wide range or because the proposed policy would place much more mass on it. The relevant criterion should have the units of policy gain.

Start with a general uncertainty interval centered at c with radius t. We will need a guarantee uniform in the center. The interval may lie on either side of zero or cross it. In the crossing case the two endpoint magnitudes sum to twice the radius. Their product is the difference of two squares. This gives a tight center-independent regret bound.
-/

def offWindow (c t : Rat) := offPick (c-t) (c+t)

/-!
**Lemma 63.1 · A product bounded by a square.** For every rational c, its square is nonnegative and the product of t minus c with t plus c is at most t squared for any rational t.

**Proof.** Write the square as a product of two factors of like sign, changing both signs if necessary. Expanding the other product subtracts that square from t squared.
-/

theorem offSquare (c t : Rat) :
    0 ≤ c^2 ∧ (t-c)*(t+c) ≤ t^2 := by
  have h := offPos [c] (fun i => i)
  simp only [offSq,offVal,offSum] at h
  grind

/-!
**Exercise 63.2 · A crossing window.** When the lower endpoint is strictly negative and the upper strictly positive, show that the balancing price is at most half the radius.

**Solution.** The spread is twice t and is positive. Multiply the price by the spread and use the price equation. Bound the resulting product of endpoint magnitudes by t squared and cancel the spread.
-/

theorem offHalf (c t : Rat) (l : c-t < 0) (u : 0 < c+t) :
    offPrice (-(c-t)) (c+t) ≤ t/2 := by
  have h : 0 < -(c-t)+(c+t) := by grind
  have p := (offBalance _ _ h).2
  have q := (offSquare c t).2
  apply Rat.le_of_mul_le_mul_left _ h
  grind

/-!
## A uniform guarantee for the action taken

The bound has to apply to the decision actually selected. A bound on the value of some unspecified procedure would give the team little guidance after it has received a measurement. The next theorem follows the branches of the same program used for the box.

**Theorem 63.3 · A budget for every center.** For every c and nonnegative t, the probability selected by the window rule is legal, gives a certificate at the returned price and has price at most t divided by two.

**Proof.** If the interval lies above or below zero, the program selects a dominant pure action and returns zero. Otherwise the positive spread licenses the balancing coin. Its interval has lower endpoint c minus t, the negative of the downside. Apply feasibility and the crossing-window bound.
-/

theorem offRadius (c t : Rat) (ht : 0 ≤ t) :
    let m := offWindow c t
    0 ≤ m.1 ∧ m.1 ≤ 1 ∧ OffCert (c-t) (c+t) m.1 m.2 ∧
      m.2 ≤ t/2 := by
  have p := offDominant (c-t) (c+t)
  dsimp only [offWindow,offPick]
  split
  · next h => exact ⟨by grind,by grind,p.1 h,by grind⟩
  · split
    · next h => exact ⟨by grind,by grind,p.2 h,by grind⟩
    · have l : c-t < 0 := by grind
      have u : 0 < c+t := by grind
      have h : 0 < -(c-t)+(c+t) := by grind
      obtain ⟨a,b⟩ := offLegal _ _ (by grind) (by grind) h
      have k := offUpper _ _ (by grind) (by grind) h
      rw [show - -(c-t) = c-t by grind] at k
      exact ⟨a,b,k,offHalf _ _ l u⟩

/-!
**Exercise 63.4 · The most difficult center.** Show that any certificate on the symmetric interval from minus t to t, for nonnegative t, requires budget at least t divided by two. Include zero radius.

**Solution.** Use the old comparator at the lower endpoint and the new comparator at the upper endpoint. The two losses sum to t, so twice their common upper bound is at least t. No division by t occurs.
-/

theorem offSymmetric (t a e : Rat) (ht : 0 ≤ t)
    (k : OffCert (-t) t a e) : t/2 ≤ e := by
  have x := (k (-t) Rat.le_refl (by grind)).1
  have y := (k t (by grind) Rat.le_refl).2
  grind

/-!
# 64. Inspect a route and then choose

Consider independent unknown returns x and y, each in the interval from minus one to one. Independence here means that the uncertainty set is their Cartesian product. There is no prior on that square. Suppose the gain from switching is sx plus ty, with s and t nonnegative and known. For example, a new rule can pull mass from a route with a known return zero and allocate it to these two routes.

**Figure 64 · The observed slice.** Measuring the first coordinate fixes a vertical slice of the uncertainty square. The second coordinate may still vary throughout its range.

Measure x exactly before deployment. What remains unknown has size t. A strategy is now a function from measured returns to probabilities of switching. The measurement comes before the coin toss and after the choice of which route to inspect. To guarantee a budget we require both regret bounds for every allowed pair of returns.
-/

def OffAudit (s t : Rat) (rule : Rat → Rat) (e : Rat) :=
  ∀ x, -1 ≤ x → x ≤ 1 →
    0 ≤ rule x ∧ rule x ≤ 1 ∧
      ∀ y, -1 ≤ y → y ≤ 1 →
        -(rule x)*(s*x+t*y) ≤ e ∧
        (1-rule x)*(s*x+t*y) ≤ e

def offFollow (s t x : Rat) := (offWindow (s*x) t).1

/-!
**Lemma 64.1 · The remaining window.** For any observed x and unmeasured y in the unit signed interval, with t nonnegative, the gain is between sx minus t and sx plus t.

**Proof.** Multiply the bounds on y by the remaining exposure t and add the known contribution. No bound on x is needed for this containment.
-/

theorem offRemaining (s t x y : Rat) (ht : 0 ≤ t)
    (l : -1 ≤ y) (u : y ≤ 1) :
    s*x-t ≤ s*x+t*y ∧ s*x+t*y ≤ s*x+t := by
  have := Rat.mul_le_mul_of_nonneg_left l ht
  have := Rat.mul_le_mul_of_nonneg_left u ht
  grind

/-!
**Exercise 64.2 · Build the contingent policy.** For t nonnegative prove that choosing the window probability after observing x guarantees a common budget t divided by two.

**Solution.** Take the center sx. The radius theorem certifies the coin and the comparisons at the returned price. Feed the remaining window inequalities into the certificate and increase the bound to half the radius.
-/

theorem offAfter (s t : Rat) (ht : 0 ≤ t) :
    OffAudit s t (offFollow s t) (t/2) := by
  intro x _ _
  obtain ⟨a,b,k,u⟩ := offRadius (s*x) t ht
  refine ⟨a,b,?_⟩
  intro y l h
  obtain ⟨p,q⟩ := offRemaining s t x y ht l h
  obtain ⟨v,w⟩ := k _ p q
  exact ⟨Rat.le_trans v u, Rat.le_trans w u⟩

/-!
## Two worlds with the same observation

A designer might offer a nonlinear strategy for using the observed value. To test any such proposal it suffices to inspect its behavior after one particular observation. The adversary can make the measured contribution vanish without constraining the unmeasured contribution.

**Theorem 64.3 · A lower bound against every strategy.** Every valid first-coordinate audit has budget at least t divided by two.

**Proof.** Set x equal to zero. Take y equal to minus one in the old comparator and plus one in the new comparator. The rule returns the same probability in both worlds. Adding the two losses eliminates it and gives t, which is at most twice the budget.
-/

theorem offBefore (s t : Rat) (rule : Rat → Rat) (e : Rat)
    (h : OffAudit s t rule e) : t/2 ≤ e := by
  have k := (h 0 (by grind) (by grind)).2.2
  have p := (k (-1) (by grind) (by grind)).1
  have q := (k 1 (by grind) (by grind)).2
  grind

/-!
**Exercise 64.4 · What is forced at a neutral observation?** For positive t show that every strategy with budget t divided by two must switch with probability one half after observing zero.

**Solution.** The two necessary endpoint losses at zero are t times the chosen probability and t times its complement. Bound each by t divided by two and cancel positive t. The two inequalities meet at one half.
-/

theorem offNeutral (s t : Rat) (rule : Rat → Rat)
    (ht : 0 < t) (h : OffAudit s t rule (t/2)) :
    rule 0 = 1/2 := by
  have k := (h 0 (by grind) (by grind)).2.2
  have p := (k (-1) (by grind) (by grind)).1
  have q := (k 1 (by grind) (by grind)).2
  have l : 1/2 ≤ rule 0 := by
    apply Rat.le_of_mul_le_mul_left _ ht
    grind
  have u : rule 0 ≤ 1/2 := by
    apply Rat.le_of_mul_le_mul_left _ ht
    grind
  grind

/-!
# 65. Which uncertainty deserves a measurement?

Return to the operator's request. The team can run one instrumented trip, choosing the route before it knows either return. Suppose each measurement costs the same and reveals a route's exact population payoff. This is a value-of-information exercise. A noisy sample from an unknown population would require an observation model and a different lower bound.

**Figure 65 · Regret with one measurement.** The bars show optimal worst-case budgets without a test, after measuring the ring road and after measuring the river. Each unit is one eighth.

If the second route is measured, rename it as the first coordinate in the strategy definition. Because both ranges are the same, reversing the order of the exposures expresses precisely this second audit. A choice of audit here is deterministic. The subsequent choice of policy may be randomized. This distinction specifies which competitors are covered by the theorem.
-/

def OffOneTest (s t e : Rat) :=
  (∃ rule, OffAudit s t rule e) ∨
  (∃ rule, OffAudit t s rule e)

def offTestPrice (s t : Rat) :=
  if t ≤ s then t/2 else s/2

/-!
**Theorem 65.1 · The optimal single measurement.** For nonnegative s and t the test price is attainable and is at most every budget achievable with one test. It equals half the smaller exposure and is achieved by inspecting a route with larger exposure.

**Proof.** If t is no greater than s, measure the first route. The contingent policy certifies t divided by two. Any strategy after this measurement must pay that much, and any strategy after the other must pay at least s divided by two. Reverse the roles for the other order. Either measurement works at a tie.
-/

theorem offChoose (s t : Rat) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    OffOneTest s t (offTestPrice s t) ∧
    ∀ e, OffOneTest s t e → offTestPrice s t ≤ e := by
  unfold offTestPrice
  constructor
  · split
    · exact Or.inl ⟨_,offAfter s t ht⟩
    · exact Or.inr ⟨_,offAfter t s hs⟩
  · intro e h
    rcases h with ⟨f,h⟩ | ⟨f,h⟩
    · have := offBefore s t f e h
      split <;> grind
    · have := offBefore t s f e h
      split <;> grind

/-!
## The alternative without a test

A manager declining the test can choose a single coin with no knowledge of x or y. We compare both plans on the very same square of worlds. Using separate intervals for the two policies would break the link with that operational question.
-/

def OffBlind (s t a e : Rat) :=
  0 ≤ a ∧ a ≤ 1 ∧
    ∀ x y, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      -a*(s*x+t*y) ≤ e ∧ (1-a)*(s*x+t*y) ≤ e

/-!
**Exercise 65.2 · A fair coin with no test.** Show that a fair coin guarantees half the sum of the two nonnegative exposures as a budget without observing either payoff.

**Solution.** The first contribution lies between minus s and s. Add the second using the remaining window. Halve both extremes to bound the two comparator losses.
-/

theorem offFairBlind (s t : Rat) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : OffBlind s t (1/2) ((s+t)/2) := by
  refine ⟨by grind,by grind,?_⟩
  intro x y a b c d
  have := Rat.mul_le_mul_of_nonneg_left a hs
  have := Rat.mul_le_mul_of_nonneg_left b hs
  have := offRemaining s t x y ht c d
  grind

/-!
**Exercise 65.3 · Two indistinguishable extremes.** Prove that any blind certificate requires budget at least half the sum of the exposures.

**Solution.** Test the old comparator with both payoffs equal to minus one. Test the new comparator with both equal to one. The same coin is used in these two situations, so adding the inequalities leaves precisely the sum of the exposures on the loss side.
-/

theorem offBlindCost (s t a e : Rat)
    (h : OffBlind s t a e) : (s+t)/2 ≤ e := by
  have k := h.2.2
  have p := (k (-1) (-1) (by grind) (by grind)
    (by grind) (by grind)).1
  have q := (k 1 1 (by grind) (by grind)
    (by grind) (by grind)).2
  grind

/-!
## How to read the result

In the following example the old policy stays at the depot for a known return of zero. The new one takes the river on half the trips, takes the ring road on a quarter and stays at the depot for the remainder. The two unknown route payoffs now range from minus one to one. This is a new data set, distinct from the fixed ring-road payment in Chapter 58.

**Corollary 65.4 · The dispatch budget.** At exposures one half and one quarter, a blind fair coin attains the optimal budget three eighths. Measuring the river attains the optimal one-test budget one eighth. Any rule measuring the ring road requires at least one quarter and this is attainable.

**Proof.** Apply the two blind bounds. The after-measurement strategy leaves only a quarter of exposure when measuring the river. Reversing the order leaves one half. Use the single-test minimum for a lower bound on any choice. The three quoted budgets follow by division by two.
-/

theorem offDispatch :
    OffBlind (1/2) (1/4) (1/2) (3/8) ∧
    (∀ a e, OffBlind (1/2) (1/4) a e → 3/8 ≤ e) ∧
    OffAudit (1/2) (1/4) (offFollow (1/2) (1/4)) (1/8) ∧
    (∀ e, OffOneTest (1/2) (1/4) e → 1/8 ≤ e) ∧
    OffAudit (1/4) (1/2) (offFollow (1/4) (1/2)) (1/4) ∧
    ∀ f e, OffAudit (1/4) (1/2) f e → 1/4 ≤ e := by
  have hs : (0:Rat) ≤ 1/2 := by grind
  have ht : (0:Rat) ≤ 1/4 := by grind
  have a := offFairBlind _ _ hs ht
  have b := offAfter (1/2) _ ht
  have c := offAfter (1/4) _ hs
  have z : ((1:Rat)/2 + 1/4)/2 = 3/8 := by grind
  have u : ((1:Rat)/4)/2 = 1/8 := by grind
  have v : ((1:Rat)/2)/2 = 1/4 := by grind
  rw [z] at a
  rw [u] at b
  rw [v] at c
  refine ⟨a,?_,b,?_,c,?_⟩
  · intro k e h
    rw [← z]
    exact offBlindCost _ _ k e h
  · intro e h
    have j := (offChoose _ _ hs ht).2 e h
    unfold offTestPrice at j
    split at j <;> grind
  · intro f e h
    have := offBefore _ _ f e h
    grind

end

/-!
# 66. Research seminar, reading guide and index

Each group in the seminar should bring a policy, a description of the experiment that generated its evidence and a proposed comparison. Give the same data to a second group charged with constructing a different world consistent with the evidence. If the two groups disagree, identify the earliest mathematical object they supplied differently. Did they change an available action, a continuation value, a probability, a reward, a comparator or the information available when a choice is made?

## Laboratory with rational arithmetic

The companion directory Experiment contains reproduce.py and its saved output results.json. Run the script with Python 3.10 or later. It requires only the standard library. The arithmetic uses fractions. The script exposes the individual steps of several examples and performs finite checks. The Lean proofs in the chapters establish the general statements independently of this implementation.

**Repair or produce.** In Chapter 8 keep two columns, one for each machine state, and let the horizon run from zero to ten. Make a third column for the difference of the two values. The question to ask of the difference column is whether the repair incentive can reverse again. Use the interval in the proof of the persistent incentive to explain why a finite printout alone is a poor way to answer this question. Change the reward for slow production and find where the original inductive argument needs modification.

**Testing a surrogate.** Set the trap charge to sixteen in Chapters 29–30. The script varies the transition probability in eighths. At one eighth, compare the two occupancy weights, the estimate two and the actual gain minus sixteen ninths. Inspect the row with zero probability separately. In the second experiment the loss is specified first. Pricing the trap to achieve it at a small positive probability can demand a large charge. Decide whether the same family would answer the question under a fixed reward cap.

**Two uses of a trajectory.** For Chapter 34 compute each departing prediction error and each eligibility separately. The two scans in the experiment return minus three halves. Repeat the hand calculation after replacing the second occurrence of the feature by zero. Then try an online update between the observations and record precisely which frozen-table identity you are no longer entitled to use.

**Selection and replay.** The two tickets in Chapter 38 perturb the action estimates in opposite directions. Compare using the selected ticket for scoring with drawing a fresh one. For Chapters 44–45 track the two entries after each full block and after its first row. Check the floor against the actual errors. At a tie draw both possible decisions and compare their losses under the reference table.

**A rare payment.** At probability one eighth change the successful payment from eight to two and then to one. Read the expected loss and the bias separately. Write down another estimator outside the comparison class of Chapter 51 before attempting to generalize the optimum. For Chapter 58 draw the old and new value lines against the same horizontal coordinate z. Draw a vertical segment between the lines, then try to realize the difference of the two unrelated extrema by such a segment.

## A finite decision study

The interval experiment visits the 153 ordered pairs of endpoints on the grid from minus one to one in steps of one eighth, including equal endpoints. For each interval it compares the analytic choice to seventeen available deployment coins with probabilities in sixteenths. The endpoint tests provide the proposed risk. An independent inner enumeration visits the grid worlds between the endpoints. The saved run checks 2,601 interval and coin pairs and 16,473 comparisons of a coin against a possible gain.

Separate the 64 intervals whose lower endpoint is negative and upper endpoint positive. On sixteen of them the exact balancing coin is on the deployment grid. The remaining forty-eight show a strict cost of restricting the coin. For example, for the interval from minus one to seven eighths the unrestricted price is seven fifteenths. The best grid price is sixty-three over one hundred twenty-eight. The experiment records the difference as a rational number. Chapter 61 supplies the lower bound even for probabilities between grid points.

The measurement experiment tests the last dispatch example on the same signed grid. It reports a worst budget of three eighths with no observation, one eighth after observing the river and one quarter after observing the ring road. Inspect the neutral observation where a lower bound is witnessed. What happens if the uncertainty set excludes that observation? Compare excluding a narrow strip around zero with imposing a linear relation between the two returns. Both constraints change the possible witnesses.

## A certificate for a restricted coin

The interval calculation suggests a practical question. A deployment service may expose only a short menu of probabilities. Its smallest probability might be positive and its largest below one. A dispatcher who can try only those settings would like a recommendation and an explanation that remains valid even for gains between the values in the test file.

Let l and u be the least and greatest possible gains, each attained in some world. For any permitted probability a write the two bills

−al,       (1−a)u.

Retain the larger of the two. To justify this rule, take an arbitrary feasible gain z. The loss against continuing the old policy is −az. It is largest at l. The loss against adopting the new policy is (1−a)z. It is largest at u. Each bill can be collected in its corresponding world, so their maximum is the exact cost against the better policy. Those same two worlds test every setting in the menu.

Start at the right end of the menu. Scan toward the left, replacing the incumbent whenever the new maximum is no larger. After the first entry the incumbent belongs to the inspected list and costs at most every entry in it. At the next entry either the old incumbent retains these properties or the new one inherits them by transitivity. At termination the chosen setting and the two endpoint worlds give a certificate. The reviewer needs only the menu and evidence that the two bounds are valid and attained. No list of interior worlds is needed.

If l is positive, the second bill dominates. The largest permitted probability minimizes it. Its cost can be strictly positive even though the new policy improves on the old one everywhere. Here uncertainty about the sign has disappeared. The restriction on the deployment service is what prevents the operator from taking the entire gain.

## Why the grid misses the balancing coin

Return to the interval from −1 to 7/8. The two bills are a and (1−a)7/8. Equality gives a = 7/15. On the menu of sixteenths every entry is either at most 7/16 or at least 8/16. In the first group the second bill is at least 63/128. In the second group the first bill is at least 1/2. At 7/16 the first bill is 56/128 and the second is 63/128. This proves optimality among all seventeen settings and gives the excess 63/128−7/15 = 49/1920.

The exact census avoids a tolerance for comparing fractions. Number the gain grid from zero through sixteen. A pair i ≤ j stands for the interval with endpoints (i−8)/8 and (j−8)/8. Let d be the positive part of 8−i and u the positive part of j−8. At setting k/16, measure loss in units of 1/128. The larger bill in these units is the maximum of dk and u(16−k). Clipping negative bills to zero leaves this maximum unchanged since one bill is always nonnegative.

When d+u is positive, the unrestricted price in those units is 16du/(d+u). This also handles one-sided intervals because one factor in the numerator vanishes. For each setting multiply its integer score by d+u and compare with 16du. On the singleton interval at zero every setting is optimal and both sides vanish. Enumerating the endpoint pairs by increasing right endpoint and then increasing left endpoint counts each interval once. The Lean companion checks the counts and the largest excess by integer arithmetic. The Python experiment takes the longer route through every intermediate gain as a separate check.

A useful stress test changes the grid of gains but leaves the menu fixed. Which of the two verification procedures still has a running time independent of the number of possible worlds inside each interval? What extra work appears if one can bound an endpoint without knowing whether a feasible world attains it?

## Questions for a research project

**Designing the menu.** Suppose the regulator may offer only three settings. The menu must be chosen before the unknown interval is announced. Which menu minimizes the largest excess over the unrestricted price on the signed grid? Try to prove a lower bound using a small selection of intervals, then compare your menu with one chosen for a continuous family of intervals.

**A shared parameter.** Let each route return be affine in the same vector of unknown weather parameters. The rules may still be compared on a common world. Which part of the sign-corner construction fails, and what optimization problem should replace it? Design a witness small enough to send to an independent verifier. Compare the size of that witness with the number of routes.

**Observation before randomization.** In Chapter 65 the first measurement is selected deterministically. Consider a game in which the operator secretly randomizes this choice after the adversary has selected a world. Determine what the adversary can know about the continuation policy. Attempt to build a single distribution over worlds supporting a lower bound for both measurement choices. An argument that supplies a different hard world after each secret draw needs careful justification.

**An estimated box.** Replace exact endpoints by intervals computed from data. Specify a simultaneous coverage event before selecting a policy. Write down the deterministic theorem available on that event. Then identify the additional statistical theorem necessary to make a probability claim. Reusing the policy-selection data to estimate its own interval should be part of the specification.

## Paths into the literature

The readings below concern wider or different models. Treat each as a request to compare assumptions. None of their external results is a hidden premise of a checked declaration.

For the finite clock and the discounted equation, begin with Richard Bellman's [A Markovian Decision Process](https://doi.org/10.1512/iumj.1957.6.56038). Write a translation dictionary from a transition law to a reader of tables. Separate the existence of a policy evaluation from an inequality that holds whenever an evaluation is supplied.

After Chapter 28 read Schulman and collaborators on [trust region policy optimization](https://proceedings.mlr.press/v37/schulman15.html). Distinguish the change of occupancy in the performance identity from a local comparison used to select a step. In the trap model calculate which states receive weight under each reading before attempting to tune the size of an update.

For temporal differences consult Sutton's [Learning to Predict by the Methods of Temporal Differences](https://jmvidal.cse.sc.edu/library/sutton88a.pdf) and Watkins and Dayan's [Q-learning](https://www.gatsby.ucl.ac.uk/~dayan/papers/wd92.html). Mark the places where a convergence argument needs assumptions about sampling across time. Compare those with the explicit finite records in Chapters 39–45. The deterministic residual tolerance in this volume may be large even when a stochastic approximation method is effective.

Compare the payment example with Wang, Agarwal and Dudík on [off-policy evaluation in contextual bandits](https://proceedings.mlr.press/v70/wang17a.html). Which properties of the logging law are given to an estimator? Then read Jiang and Li on [doubly robust evaluation in reinforcement learning](https://proceedings.mlr.press/v48/jiang16.html). Compare a correction at each step with one correction paid at the end of an episode. Identify what must be estimated to use the method when a target population average cannot be read directly.

For a study of policy learning under limited data, compare Jin, Yang and Wang on [pessimism in offline reinforcement learning](https://proceedings.mlr.press/v139/jin21e.html) with the work of Zhan and collaborators on [realizability and single-policy concentrability](https://proceedings.mlr.press/v178/zhan22a.html). Specify the learner's available function class and the law under which each proposed error is measured. Which parts of the error can be hidden on rarely visited states?

Read Khan, Saveski and Ugander on [sharp partial identification under smoothness](https://proceedings.mlr.press/v235/khan24b.html). In our box the adversary can set each unknown return independently. A smoothness restriction connects unknown entries even at different contexts. Revisit the two corner witnesses and check whether they satisfy the additional constraints before using their budget as a lower bound.

For a recent preprint discussion, use Zhao and Qin's [Safe to Switch](https://arxiv.org/abs/2612.28655). Their replacement mechanism acts on a sampled action and permits a fresh draw at individual stages. Contrast its information requirements with those of the single episode coin here. Write out a two-stage path that one construction can realize but the other cannot, specifying the action support of both original policies at both times.

## Subject index by chapter

**A–C.** Action choice, 3–6, 13, 19 and 45. Advantage, 19, 27–30. Approximate greediness, 13, 23–25. Audit, 63–65. Bellman recursion, 4–6, 11–12. Box of returns, 55–58. Clipping, 50–51. Common world, 46, 57–58. Comparison principle, 17–20. Concentrability, 66. Coverage of actions, 41–43. Coverage of a target law, 47–49.

**D–H.** Discount, 16–18, 31–33. Doubly robust score, 52–54. Eligibility, 34–35. Energy, 53–54. Error propagation, 12–15, 22–25, 40–45. Exploration, 39–43. Finite horizon, 4–10. Function approximation, 66. Greedy stability, 25 and 45. History, 7 and 48.

**I–P.** Identification, 55–58. Importance weighting, 47–52. Information order, 59–65. Logged transitions, 39–45. Lottery, 1–2. Maximum bias, 38. Measurement, 63–65. Minimax regret, 59–62. Monte Carlo, 36–37. Occupancy, 26–30. Off-policy evaluation, 46–58. Planning, 1–15. Policy iteration, 19–25. Potential shaping, 10. Prediction residuals, 32, 52.

**Q–Z.** Q-learning, 39–45. Randomization, 7, 59–62. Regret, 59–65. Repair, 8. Return, 5, 31–33. Simulation error, 14–15. Step size, 35–37 and 42. Surrogate, 28–30. Sweep, 41–44. Temporal differences, 31–35. Terminal value, 5, 10, 31. Transition, 1, 4, 16. Uncertainty, 49, 55–65. Value of information, 63–65. Worst-case completion, 56–57.
-/

end C37
