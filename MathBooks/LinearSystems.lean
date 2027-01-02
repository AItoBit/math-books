import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear Systems in Lean

An independent proof companion in English. This is a partial edition. Numbers in
the text locate results and exercises in George J. Pappas, Linear Systems Theory,
Pella Press, 2027, DOI 10.5281/zenodo.23087184. Page references use printed
numbers. Add sixteen to find the corresponding sheet in the original PDF.

A useful first question about a set of possible states is whether we may
superpose two experiments. A second question is whether a measurement can
distinguish their initial conditions. The first leads to subspaces. The second
turns the same algebra into an instrument for studying a system over time.

Each proof below has a name. The small calculations use real scalars, even
when the data happen to be integers. Where the argument only uses the field
laws the scalar field is a parameter.
-/

namespace AItoBit.Systems.Spaces

open Module
open scoped Matrix RealInnerProductSpace

section Algebra
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-!
## A cancellation argument worth reusing

Proposition 1.1 and Exercise 1.1, pages 4 and 25. An additive identity is
determined by its effect on zero. Two proposed inverses give equal sums
after adding the same vector, so cancellation identifies them.

To study a scalar acting on the zero vector, expand the zero vector as a
sum of two zeros. The resulting vector is equal to twice itself. Cancelling
one copy gives the answer. There is a parallel argument with zero as a
scalar. Keeping the two roles of zero separate matters when we invert a
nonzero scalar in the final step.
-/

theorem identity_unique (e : V) (h : ∀ x : V, e + x = x) : e = 0 := by
  simpa only [add_zero] using h 0

theorem inverse_unique (x y z : V) (hy : x + y = 0) (hz : x + z = 0) :
    y = z :=
  add_left_cancel (hy.trans hz.symm)

theorem scalar_zero (K : Type*) [Field K] [Module K V] (x : V) :
    (0 : K) • x = 0 := by
  have h : (0 : K) • x + (0 : K) • x = (0 : K) • x + 0 := by
    rw [← add_smul, add_zero, add_zero]
  exact add_left_cancel h

theorem negative_unit (K : Type*) [Field K] [Module K V] (x : V) :
    (-1 : K) • x = -x := by
  apply inverse_unique x
  · calc
      x + (-1 : K) • x = (1 : K) • x + (-1 : K) • x := by rw [one_smul]
      _ = 0 := by rw [← add_smul, add_neg_cancel, scalar_zero K]
  · exact add_neg_cancel x

theorem scale_origin (a : K) : a • (0 : V) = 0 := by
  have h : a • (0 : V) + a • (0 : V) = a • (0 : V) + 0 := by
    rw [← smul_add, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_product (a : K) (x : V) (h : a • x = 0) : a = 0 ∨ x = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  calc
    x = (a⁻¹ * a) • x := by rw [inv_mul_cancel₀ ha, one_smul]
    _ = 0 := by rw [mul_smul, h, scale_origin]

/-!
## When does a collection of states form a subspace?

Theorem 1.1, page 7. A set of vectors is represented by a predicate. We
ask for an actual submodule with precisely that predicate as its carrier.
The witness of nonemptiness is essential. The empty set passes both
universal closure tests. Multiplication by zero turns the witness into
the missing origin.

Example 1.11, page 8. The same test distinguishes a plane given by a
homogeneous equation from its displaced copies. Evaluating at the origin
already rules out every nonzero displacement.
-/

def Realized (K : Type*) [Field K] [Module K V] (s : Set V) : Prop :=
  ∃ W : Submodule K V, (W : Set V) = s

theorem closure_test (K : Type*) [Field K] [Module K V] (s : Set V)
    (hs : s.Nonempty) :
    Realized K s ↔
      (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ (∀ a : K, ∀ x ∈ s, a • x ∈ s) := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨fun _ hx _ hy => W.add_mem hx hy, fun a _ hx => W.smul_mem a hx⟩
  · rintro ⟨add, scale⟩
    obtain ⟨z, hz⟩ := hs
    have h0 := scale 0 z hz
    rw [zero_smul] at h0
    exact ⟨{ carrier := s
             zero_mem' := h0
             add_mem' := fun {x y} hx hy => add x hx y hy
             smul_mem' := fun a x hx => scale a x hx }, rfl⟩

theorem plane_test (d : ℝ) :
    Realized ℝ {x : ℝ × ℝ × ℝ | x.1 + 2 * x.2.1 - x.2.2 = d} ↔ d = 0 := by
  constructor
  · rintro ⟨W, hW⟩
    have h : (0 : ℝ × ℝ × ℝ) ∈ (W : Set _) := W.zero_mem
    rw [hW] at h
    change (0 : ℝ) + 2 * 0 - 0 = d at h
    simpa using h.symm
  · rintro rfl
    let s := {x : ℝ × ℝ × ℝ | x.1 + 2 * x.2.1 - x.2.2 = 0}
    have hs : s.Nonempty := ⟨0, by change (0 : ℝ) + 2 * 0 - 0 = 0; norm_num⟩
    apply (closure_test ℝ s hs).2
    constructor
    · intro x hx y hy
      change x.1 + 2 * x.2.1 - x.2.2 = 0 at hx
      change y.1 + 2 * y.2.1 - y.2.2 = 0 at hy
      change x.1 + y.1 + 2 * (x.2.1 + y.2.1) - (x.2.2 + y.2.2) = 0
      linarith
    · intro a x hx
      change x.1 + 2 * x.2.1 - x.2.2 = 0 at hx
      change a * x.1 + 2 * (a * x.2.1) - a * x.2.2 = 0
      linarith only [congrArg (fun t : ℝ => a * t) hx]

/-!
## Combining state constraints

Propositions 1.2 and 1.3, pages 8 to 11. Intersection means meeting both
constraints. The sum permits an independent choice from each space. The
membership equivalence below identifies this description with the lattice
join. The span has an analogous universal property.

Exercise 1.4. Choose one vector exclusive to each space. If the union were
closed, their sum would lie on one side. Subtract the vector from that side.
The other one would have to belong there too. Conversely, under inclusion
the larger space already is the union.
-/

theorem intersection_test (U W : Submodule K V) (x : V) :
    x ∈ U ⊓ W ↔ x ∈ U ∧ x ∈ W := Iff.rfl

theorem sum_test (U W : Submodule K V) (x : V) :
    x ∈ U ⊔ W ↔ ∃ u ∈ U, ∃ w ∈ W, u + w = x :=
  Submodule.mem_sup

theorem least_span (s : Set V) (U : Submodule K V) :
    Submodule.span K s ≤ U ↔ s ⊆ (U : Set V) :=
  Submodule.span_le

theorem union_test (U W : Submodule K V) :
    Realized K ((U : Set V) ∪ (W : Set V)) ↔ U ≤ W ∨ W ≤ U := by
  constructor
  · rintro ⟨S, hS⟩
    by_cases h : U ≤ W
    · exact Or.inl h
    right
    obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp (show ¬(U : Set V) ⊆ W from h)
    intro w hw
    have us : u ∈ (S : Set V) := by rw [hS]; exact Or.inl hu
    have ws : w ∈ (S : Set V) := by rw [hS]; exact Or.inr hw
    have sum : u + w ∈ (S : Set V) := S.add_mem us ws
    rw [hS] at sum
    rcases sum with left | right
    · simpa using U.sub_mem left hu
    · exact (hnu (by simpa using W.sub_mem right hw)).elim
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_self_of_subset_left h).symm⟩
    · exact ⟨U, (Set.union_eq_self_of_subset_right h).symm⟩

/-!
## Counting directions and recovering coefficients

Theorem 1.2 and Exercise 1.6. For a finite ambient space the sum counts
the common directions only once. The addition identity precedes subtraction
so that truncation of natural numbers cannot mask an error.

Proposition 1.4. A basis identifies the space with finitely supported
coefficients. Inverting the coordinate map constructs a vector. Applying
the map again proves uniqueness of its coefficients.
-/

theorem finite_from_generators {m : ℕ} (f : Fin m → V)
    (hf : Submodule.span K (Set.range f) = ⊤) : FiniteDimensional K V := by
  change Module.Finite K V
  rw [Module.finite_def, Submodule.fg_def]
  exact ⟨Set.range f, Set.finite_range f, hf⟩

theorem exchange_bound {m : ℕ} (f : Fin m → V)
    (hf : Submodule.span K (Set.range f) = ⊤) (g : Fin (m + 1) → V) :
    ¬ LinearIndependent K g := by
  letI := finite_from_generators f hf
  have bound : finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card (Fin m) :=
    finrank_range_le_card (R := K) f
  rw [hf, finrank_top, Fintype.card_fin] at bound
  intro hg
  have lower := hg.fintype_card_le_finrank
  rw [Fintype.card_fin] at lower
  exact Nat.not_succ_le_self m (lower.trans bound)

theorem independent_size_iff_span [FiniteDimensional K V] {m : ℕ} (g : Fin m → V)
    (hg : LinearIndependent K g) :
    Submodule.span K (Set.range g) = ⊤ ↔ m = finrank K V := by
  have dim := finrank_span_eq_card hg
  rw [Fintype.card_fin] at dim
  constructor
  · intro h
    rw [h, finrank_top] at dim
    exact dim.symm
  · intro h
    exact Submodule.eq_top_of_finrank_eq (dim.trans h)

theorem dimension_bound [FiniteDimensional K V] (U : Submodule K V) :
    finrank K U ≤ finrank K V := U.finrank_le

theorem count_directions [FiniteDimensional K V] (U W : Submodule K V) :
    finrank K (U ⊔ W : Submodule K V) =
      finrank K U + finrank K W - finrank K (U ⊓ W : Submodule K V) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq U W, Nat.add_sub_cancel]

theorem unique_coordinates {ι : Type*} (b : Basis ι K V) (x : V) :
    ∃! c : ι →₀ K, b.repr.symm c = x := by
  refine ⟨b.repr x, b.repr.symm_apply_apply x, ?_⟩
  intro c hc
  exact b.repr.symm.injective (hc.trans (b.repr.symm_apply_apply x).symm)

end Algebra

end AItoBit.Systems.Spaces

/-!
## Two independent causes of an output

Compare Definition 6.2, Proposition 6.2 and Theorem 6.1 on printed pages 133 and 134.
Think of X as the initial state, U as a whole input record and Y as a whole output
record. A test of superposition must scale each initial state together with its own
input. Testing only one cause at a time would fail to detect a product of the two.

Take both weights equal to one to recover addition. A zero second weight then
isolates scaling. Conversely, first separate the two terms by addition and then
move each scalar outside the response.
-/

namespace AItoBit.Systems.Dynamics

section Theory

variable {K X U Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
variable [AddCommGroup Y] [Module K Y]

def superposes (R : Type*) [Field R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V → W) : Prop :=
  ∀ (a b : R) (p q : V), f (a • p + b • q) = a • f p + b • f q

theorem superposes_iff (f : X → Y) :
    superposes K f ↔
      (∀ p q, f (p + q) = f p + f q) ∧ (∀ (a : K) p, f (a • p) = a • f p) := by
  constructor
  · intro h
    exact ⟨fun p q => by simpa using h 1 1 p q,
           fun a p => by simpa using h a 0 p p⟩
  · rintro ⟨ha, hs⟩ a b p q
    rw [ha, hs, hs]

theorem silent_origin (f : X → Y) (h : superposes K f) : f 0 = 0 := by
  simpa using h 0 0 0 0

/-!
For the split, embed each space along its own axis in the product. Restricting
a linear response to these embeddings yields two linear maps. Their values sum
to the original output, and a sum of maps acting on different coordinates gives
the converse. Evaluating with a zero component identifies each map uniquely.
-/

theorem separate_causes (f : X × U → Y) :
    superposes K f ↔
      ∃ (L : X →ₗ[K] Y) (M : U →ₗ[K] Y), ∀ x u, f (x, u) = L x + M u := by
  constructor
  · intro h
    obtain ⟨ha, hs⟩ := (superposes_iff (K := K) f).mp h
    let F : (X × U) →ₗ[K] Y := { toFun := f, map_add' := ha, map_smul' := hs }
    refine ⟨F.comp (LinearMap.inl K X U), F.comp (LinearMap.inr K X U), ?_⟩
    intro x u
    change f (x, u) = f (x, 0) + f (0, u)
    rw [← ha, Prod.mk_add_mk, add_zero, zero_add]
  · rintro ⟨L, M, e⟩
    have eq : f = ⇑(L.coprod M) := by
      funext p
      exact e p.1 p.2
    rw [eq]
    intro a b p q
    rw [map_add, map_smul, map_smul]

theorem axes_values (f : X × U → Y) (L : X →ₗ[K] Y) (M : U →ₗ[K] Y)
    (e : ∀ x u, f (x, u) = L x + M u) (x : X) (u : U) :
    f (x, 0) = L x ∧ f (0, u) = M u ∧ f (x, u) = f (x, 0) + f (0, u) := by
  simp [e]

/-!
## A clock and a product of maps

Definition 8.1 and Proposition 8.1, parts one to three, appear on printed
pages 190 and 191. Choose any initial instant as the origin and use elapsed
ticks for all subscripts. The transition takes its start first and its end
second. Only forward intervals carry a dynamical meaning. For a reversed
interval the recursion returns the identity as a convention.

The newest update acts on the entire previous product. Thus splitting an
interval at an intermediate tick places the later segment on the left.
No cancellation is involved, so a singular update is allowed.
-/

variable (A : ℕ → Module.End K X) (B : ℕ → U →ₗ[K] X)
variable (C : ℕ → X →ₗ[K] Y) (D : ℕ → U →ₗ[K] Y)

def transport (s : ℕ) : ℕ → Module.End K X
  | 0 => 1
  | t + 1 => if s ≤ t then (A t).comp (transport s t) else 1

theorem transport_same (s : ℕ) : transport A s s = 1 := by
  cases s with
  | zero => rfl
  | succ s => rw [transport, if_neg (by omega : ¬ s + 1 ≤ s)]

theorem transport_step {s t : ℕ} (h : s ≤ t) :
    transport A s (t + 1) = (A t).comp (transport A s t) := by
  rw [transport, if_pos h]

theorem transport_join {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (x : X) :
    transport A s t (transport A r s x) = transport A r t x := by
  induction t, hst using Nat.le_induction with
  | base => rw [transport_same, Module.End.one_eq_id, LinearMap.id_apply]
  | succ t ht ih =>
    rw [transport_step A ht, transport_step A (hrs.trans ht),
        LinearMap.comp_apply, LinearMap.comp_apply, ih]

theorem constant_transport (F : Module.End K X) (s t : ℕ) :
    transport (fun _ => F) s t = F ^ (t - s) := by
  induction t with
  | zero => simp [transport]
  | succ t ih =>
    rw [transport]
    by_cases h : s ≤ t
    · have e : t + 1 - s = t - s + 1 := by omega
      rw [if_pos h, ih, e, pow_succ', Module.End.mul_eq_comp]
    · have e : t + 1 - s = 0 := by omega
      rw [if_neg h, e, pow_zero]

/-!
## Tracking every injection

Theorem 8.1 on printed page 190 starts with the state at tick zero. An input
at tick k first contributes to the state at the following tick. Its transition
therefore starts one tick later than the input. To pass to the next horizon,
extend each existing term and add the newest injection with an identity
transition. The empty range at the origin leaves only the initial state.
-/

def state (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | t + 1 => A t (state x u t) + B t (u t)

def output (p : X × (ℕ → U)) (t : ℕ) : Y :=
  C t (state A B p.1 p.2 t) + D t (p.2 t)

theorem state_formula (x : X) (u : ℕ → U) (t : ℕ) :
    state A B x u t = transport A 0 t x +
      ∑ k ∈ Finset.range t, transport A (k + 1) t (B k (u k)) := by
  induction t with
  | zero => simp [state, transport]
  | succ t ih =>
    rw [state, ih, map_add, map_sum, Finset.sum_range_succ,
        transport_step A (Nat.zero_le t), transport_same, LinearMap.comp_apply,
        ← add_assoc]
    have e : (∑ k ∈ Finset.range t, A t (transport A (k + 1) t (B k (u k)))) =
        ∑ k ∈ Finset.range t, transport A (k + 1) (t + 1) (B k (u k)) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have h : k + 1 ≤ t := Finset.mem_range.mp hk
      rw [transport_step A h, LinearMap.comp_apply]
    rw [e, Module.End.one_eq_id, LinearMap.id_apply]

theorem output_formula (x : X) (u : ℕ → U) (t : ℕ) :
    output A B C D (x, u) t = C t (transport A 0 t x) +
      (∑ k ∈ Finset.range t, C t (transport A (k + 1) t (B k (u k)))) +
      D t (u t) := by
  unfold output
  rw [state_formula, map_add, map_sum]

/-!
The current input reaches the output immediately only through D. In the
state recursion equal past records force equal current states. This second
proof uses induction directly and checks the horizon independently of the sum.
-/

theorem past_suffices (x : X) (u v : ℕ → U) (t : ℕ)
    (h : ∀ k < t, u k = v k) : state A B x u t = state A B x v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, state, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h t (Nat.lt_succ_self t)]

theorem state_mix (a b : K) (x z : X) (u v : ℕ → U) (t : ℕ) :
    state A B (a • x + b • z) (a • u + b • v) t =
      a • state A B x u t + b • state A B z v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state, ih, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add]
    exact add_add_add_comm _ _ _ _

theorem output_mix : superposes K (output A B C D) := by
  intro a b p q
  funext t
  change C t (state A B (a • p.1 + b • q.1) (a • p.2 + b • q.2) t) +
    D t (a • p.2 t + b • q.2 t) =
    a • (C t (state A B p.1 p.2 t) + D t (p.2 t)) +
    b • (C t (state A B q.1 q.2 t) + D t (q.2 t))
  rw [state_mix]
  simp only [map_add, map_smul, smul_add]
  exact add_add_add_comm _ _ _ _

theorem output_split (x : X) (u : ℕ → U) :
    output A B C D (x, u) = output A B C D (x, 0) + output A B C D (0, u) := by
  obtain ⟨L, M, e⟩ := (separate_causes (K := K) (output A B C D)).mp
    (output_mix A B C D)
  exact (axes_values _ L M e x u).2.2

/-!
## The constant clock

Proposition 6.1 on printed pages 130 and 131 is obtained by replacing
every ordered product with a power. The exponent after the last injection
is zero. A readout without feedthrough only sees the preceding inputs.
-/

theorem constant_state (F : Module.End K X) (G : U →ₗ[K] X)
    (x : X) (u : ℕ → U) (t : ℕ) :
    state (fun _ => F) (fun _ => G) x u t =
      (F ^ t) x + ∑ k ∈ Finset.range t, (F ^ (t - (k + 1))) (G (u k)) := by
  rw [state_formula]
  simp only [constant_transport, Nat.sub_zero]

theorem constant_output (F : Module.End K X) (G : U →ₗ[K] X) (H : X →ₗ[K] Y)
    (x : X) (u : ℕ → U) (t : ℕ) :
    H (state (fun _ => F) (fun _ => G) x u t) =
      H ((F ^ t) x) + ∑ k ∈ Finset.range t, H ((F ^ (t - (k + 1))) (G (u k))) := by
  rw [constant_state, map_add, map_sum]

end Theory

/-!
## A readout with a delay

Exercise 6.1 on printed page 158 uses a two dimensional state. The first
coordinate is the readout. Each injection changes only the second coordinate,
so the current update cannot change the immediately following readout.

Represent an operator by its action on an arbitrary coordinate pair. The two
identities for its square and cube determine both columns at once. The direct
calculation and the expansion by input times yield the same final state. The
first component consequently gives the required final output in both methods.
-/

noncomputable section

def plant (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -2 * z.1 - 3 * z.2)

def inject (a : ℝ) : ℝ × ℝ := (0, a)

def tick (z : ℝ × ℝ) (a : ℝ) : ℝ × ℝ := plant z + inject a

def readFour (z : ℝ × ℝ) (a b c : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (z.1, (tick z a).1, (tick (tick z a) b).1, (tick (tick (tick z a) b) c).1)

theorem ex61_states :
    tick (1, 0) 1 = (0, -1) ∧
    tick (tick (1, 0) 1) 0 = (-1, 3) ∧
    tick (tick (tick (1, 0) 1) 0) 1 = (3, -6) := by
  norm_num [tick, plant, inject, Prod.mk_add_mk]

theorem ex61_readout : readFour (1, 0) 1 0 1 = (1, 0, -1, 3) := by
  norm_num [readFour, tick, plant, inject, Prod.mk_add_mk]

theorem ex61_powers (x y : ℝ) :
    plant (plant (x, y)) = (-2*x - 3*y, 6*x + 7*y) ∧
    plant (plant (plant (x, y))) = (6*x + 7*y, -14*x - 15*y) := by
  constructor <;> apply Prod.ext <;> dsimp [plant] <;> ring

theorem ex61_by_injection :
    plant (plant (plant (1, 0))) + plant (plant (inject 1)) +
      plant (inject 0) + inject 1 = (3, -6) := by
  norm_num [plant, inject, Prod.mk_add_mk]

/-!
The free trace reaches six at tick three, while the applied input contributes
negative three. Looking only at the sum would conceal the size of the two
components. The final identity checks all four times together.
-/

theorem ex61_components :
    readFour (1, 0) 0 0 0 = (1, 0, -2, 6) ∧
    readFour (0, 0) 1 0 1 = (0, 0, 1, -3) := by
  norm_num [readFour, tick, plant, inject, Prod.mk_add_mk]

theorem ex61_addition :
    readFour (1, 0) 1 0 1 = readFour (1, 0) 0 0 0 + readFour (0, 0) 1 0 1 := by
  rw [ex61_readout, ex61_components.1, ex61_components.2]
  norm_num [Prod.mk_add_mk]

/-!
## Reversing the order changes the answer

For Exercise 8.1 on printed page 215, let the first map shear the horizontal
coordinate, the next shear the vertical coordinate, and the last double the
horizontal coordinate. The notation leg20 refers to a trip from zero to two.

A product in reverse chronological action sends the first basis vector to a
vector with first coordinate four. For every possible forward segment among
these three updates that coordinate is either one or two. One test vector
therefore distinguishes the wrong product from every legal transition.
-/

def shearX (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.2)
def shearY (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.1 + z.2)
def doubleX (z : ℝ × ℝ) : ℝ × ℝ := (2*z.1, z.2)

def leg20 (z : ℝ × ℝ) := shearY (shearX z)
def leg31 (z : ℝ × ℝ) := doubleX (shearY z)
def leg30 (z : ℝ × ℝ) := doubleX (leg20 z)
def backwardsOrder (z : ℝ × ℝ) := shearX (shearY (doubleX z))

theorem ex81_forward (x y : ℝ) :
    leg20 (x, y) = (x+y, x+2*y) ∧
    leg31 (x, y) = (2*x, x+y) ∧
    leg30 (x, y) = (2*x+2*y, x+2*y) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    dsimp [leg30, leg31, leg20, shearX, shearY, doubleX] <;> ring

theorem ex81_composition (z : ℝ × ℝ) : leg31 (shearX z) = leg30 z := rfl

theorem ex81_reversal (x y : ℝ) : backwardsOrder (x, y) = (4*x+y, 2*x+y) := by
  apply Prod.ext <;> dsimp [backwardsOrder, shearX, shearY, doubleX] <;> ring

theorem ex81_exclusion (F : ℝ × ℝ → ℝ × ℝ)
    (h : F ∈ [id, shearX, shearY, doubleX, leg20, leg31, leg30]) :
    backwardsOrder ≠ F := by
  intro e
  have t := congrArg (fun g : ℝ × ℝ → ℝ × ℝ => (g (1, 0)).1) e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [backwardsOrder, leg20, leg31, leg30, shearX, shearY, doubleX] at t

/-!
For the forced run, count the three injections separately. The earliest
one travels through two more operators. The latest one never travels at all.
For reversal of the state evolution, first undo the scale and then undo each
shear. The determinant is computed from the images of both basis vectors.
-/

theorem ex81_direct :
    doubleX (shearY (shearX (1, 0) + inject 1) + inject 1) + inject 1 = (2, 4) := by
  norm_num [doubleX, shearY, shearX, inject, Prod.mk_add_mk]

theorem ex81_by_injection :
    leg30 (1, 0) + leg31 (inject 1) + doubleX (inject 1) + inject 1 = (2, 4) := by
  norm_num [leg30, leg31, leg20, doubleX, shearY, shearX, inject, Prod.mk_add_mk]

def undo30 (z : ℝ × ℝ) := (z.1 - z.2, z.2 - z.1 / 2)

theorem ex81_inverse (z : ℝ × ℝ) : undo30 (leg30 z) = z ∧ leg30 (undo30 z) = z := by
  constructor <;> apply Prod.ext <;>
    dsimp [undo30, leg30, leg20, doubleX, shearY, shearX] <;> ring

theorem ex81_determinant :
    (leg30 (1, 0)).1 * (leg30 (0, 1)).2 - (leg30 (1, 0)).2 * (leg30 (0, 1)).1 =
      2 := by
  norm_num [leg30, leg20, doubleX, shearY, shearX]

end

end AItoBit.Systems.Dynamics
