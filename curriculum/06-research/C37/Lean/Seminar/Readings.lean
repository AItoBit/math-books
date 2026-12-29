import C37

set_option warningAsError true

namespace C37.Readings

/-!
# Transition readers as probability vectors

Chapter 16 starts with four rules for a reader. For a finite state
space enumerated without repetitions these rules recover the usual
formula for an expectation. Evaluate the reader on the indicator of
each state to obtain its mass. A partial sum then reads the table
that vanishes outside the indicated states. The empty enumeration
causes no exception because the normalization rule excludes a law
on an empty state space.
-/

variable {S : Type}

def sumOn (f : S → Rat) : List S → Rat
  | [] => 0
  | i :: rest => f i + sumOn f rest

def weighted (J : List S) (w : S → Rat) : DpRead S :=
  fun f => sumOn (fun i => w i * f i) J

theorem constants (J : List S) (w : S → Rat) (c : Rat) :
    weighted J w (fun _ => c) = sumOn w J * c := by
  unfold weighted
  induction J with
  | nil => simp only [sumOn]; grind
  | cons i J ih => simp only [sumOn, ih]; grind

theorem addition (J : List S) (w : S → Rat) (f g : DpTable S) :
    weighted J w (fun i => f i + g i) =
      weighted J w f + weighted J w g := by
  unfold weighted
  induction J with
  | nil => simp only [sumOn]; grind
  | cons i J ih => simp only [sumOn, ih]; grind

theorem scale (J : List S) (w : S → Rat) (c : Rat) (f : DpTable S) :
    weighted J w (fun i => c * f i) = c * weighted J w f := by
  unfold weighted
  induction J with
  | nil => simp only [sumOn]; grind
  | cons i J ih => simp only [sumOn, ih]; grind

theorem order (J : List S) (w : S → Rat) (hw : ∀ i, 0 ≤ w i)
    (f g : DpTable S) (h : ∀ i, f i ≤ g i) :
    weighted J w f ≤ weighted J w g := by
  unfold weighted
  induction J with
  | nil => exact Rat.le_refl
  | cons i J ih =>
    have m := Rat.mul_le_mul_of_nonneg_left (h i) (hw i)
    simp only [sumOn]
    grind only

theorem normalized (J : List S) (w : S → Rat)
    (hw : ∀ i, 0 ≤ w i) (h : sumOn w J = 1) :
    DpLaw (weighted J w) := by
  refine ⟨?_, addition J w, scale J w, order J w hw⟩
  intro c
  rw [constants, h]
  grind only

section

variable [DecidableEq S] {L : DpRead S}

def hit (i : S) : DpTable S := fun j => if j = i then 1 else 0

def cut (J : List S) (f : DpTable S) : DpTable S :=
  fun j => if j ∈ J then f j else 0

theorem positive (law : DpLaw L) (i : S) : 0 ≤ L (hit i) := by
  have h := law.mono (fun _ => 0) (hit i) (by
    intro j
    unfold hit
    split <;> grind)
  rw [law.unit] at h
  exact h

theorem contribution (law : DpLaw L) (J : List S) (nj : J.Nodup)
    (f : DpTable S) :
    L (cut J f) = weighted J (fun i => L (hit i)) f := by
  unfold weighted
  induction J with
  | nil =>
    have a : cut [] f = fun _ => 0 := by
      funext j
      simp [cut]
    rw [a, law.unit, sumOn]
  | cons i J ih =>
    obtain ⟨hi, rest⟩ := List.nodup_cons.mp nj
    have a : cut (i :: J) f =
        fun j => f i * hit i j + cut J f j := by
      funext j
      by_cases eq : j = i
      · subst j
        simp [cut, hit, hi]
        grind only
      · simp [cut, hit, eq]
        grind only
    rw [a, law.add (fun j => f i * hit i j) (cut J f),
        law.mul, ih rest, sumOn]
    grind only

theorem reconstruct (law : DpLaw L) (J : List S)
    (nj : J.Nodup) (all : ∀ i, i ∈ J) :
    L = weighted J (fun i => L (hit i)) := by
  funext f
  have h : cut J f = f := by
    funext j
    simp [cut, all j]
  have t := contribution law J nj f
  rw [h] at t
  exact t

end

theorem representation (J : List S) (nj : J.Nodup) (all : ∀ i, i ∈ J)
    (L : DpRead S) :
    DpLaw L ↔ ∃ w : S → Rat,
      (∀ i, 0 ≤ w i) ∧ sumOn w J = 1 ∧ L = weighted J w := by
  classical
  constructor
  · intro law
    have eq := reconstruct law J nj all
    refine ⟨fun i => L (hit i), positive law, ?_, eq⟩
    have t := law.unit 1
    rw [eq, constants] at t
    grind only
  · rintro ⟨w, pos, mass, rfl⟩
    exact normalized J w pos mass

end C37.Readings
