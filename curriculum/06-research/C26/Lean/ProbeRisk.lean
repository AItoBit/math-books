import C26Lab.Formalization
import ProbeThreshold

set_option warningAsError true

namespace C26.ProbeRisk

open C26.Formalization C26.ProbeThreshold

/-!
# Chapter 57. From a pilot certificate to a failure count

A ticket is an ordered sequence of fresh probes sampled with replacement.
Repeated entries keep their multiplicities. We work in integer units and
clear the sample size before making a comparison with the error budget.
-/

variable {α : Type}

def tickets (xs : List α) : Nat → (List α → Int) → Int
  | 0, f => f []
  | n+1, f => total xs (fun x => tickets xs n (fun w => f (x :: w)))

private theorem affine (xs : List α) (a b : Int) (f : α → Int) :
    total xs (fun x => a * f x + b) =
      a * total xs f + (xs.length : Int) * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    grind

theorem population (xs : List α) (m : Nat) :
    tickets xs m (fun _ => 1) = (xs.length : Int)^m := by
  induction m with
  | zero => simp [tickets]
  | succ m ih =>
    rw [tickets]
    simp only [ih]
    have h := affine xs 0 ((xs.length : Int)^m) (fun _ => 0)
    simpa [Int.pow_succ, Int.mul_comm] using h

private theorem expand (xs : List α) (e : α → Int) (c d : Int) :
    total xs (fun x => (c + e x)^2 + d) =
      (xs.length : Int) * (c^2+d) + 2*c*total xs e + total xs (fun x => (e x)^2) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    grind

/-- The extra offset permits induction after conditioning on the first ticket. -/
theorem sum_squares (xs : List α) (m : Nat) (e : α → Int) (s : Int)
    (center : total xs e = 0)
    (second : total xs (fun x => (e x)^2) = (xs.length : Int)*s) (c : Int) :
    tickets xs m (fun w => (c + total w e)^2) =
      (xs.length : Int)^m * (c^2 + (m : Int)*s) := by
  induction m generalizing c with
  | zero => simp [tickets, total]
  | succ m ih =>
    have step (x : α) : (fun w => (c + total (x :: w) e)^2) =
        (fun w => (c + e x + total w e)^2) := by
      funext w
      simp [total, Int.add_assoc]
    rw [tickets]
    simp only [step, ih]
    have scale := affine xs ((xs.length : Int)^m) 0
      (fun x => (c + e x)^2 + (m : Int)*s)
    simp only [Int.add_zero, Int.mul_zero] at scale
    rw [scale, expand, center, second, Int.natCast_succ, Int.pow_succ]
    grind

/-- A pointwise bound lifts through all the independent draws. -/
theorem weighted_le (xs : List α) (m : Nat) (t : Int) (f g : List α → Int)
    (le : ∀ w : List α, w.length = m → (∀ x ∈ w, x ∈ xs) → t * f w ≤ g w) :
    t * tickets xs m f ≤ tickets xs m g := by
  have lift (ys : List α) (u v : α → Int) (h : ∀ x ∈ ys, t * u x ≤ v x) :
      t * total ys u ≤ total ys v := by
    induction ys with
    | nil => simp [total]
    | cons x ys ih =>
      simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
      exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  induction m generalizing f g with
  | zero => exact le [] rfl (by simp)
  | succ m ih =>
    rw [tickets, tickets]
    apply lift
    intro x hx
    apply ih
    intro w len mem
    apply le (x :: w) (by simp [len])
    exact List.forall_mem_cons.mpr ⟨hx, mem⟩

def fails (m a : Nat) (e : α → Int) (q : List α → Int) (w : List α) : Int :=
  let r := total w e + q w
  if (m : Int)*a ≤ r ∨ r ≤ -((m : Int)*a) then 1 else 0

private theorem lower_square (x y : Int) (h : y ≤ x) (p : 0 ≤ y) :
    y^2 ≤ x^2 := by
  have pos := Int.mul_nonneg (show 0 ≤ x-y by omega) (show 0 ≤ x+y by omega)
  grind

theorem error_event (m a b : Nat) (e : α → Int) (q : List α → Int)
    (w : List α) (h : -((m : Int)*b) ≤ q w ∧ q w ≤ (m : Int)*b) (gap : b < a) :
    ((m : Int)*(a-b : Nat))^2 * fails m a e q w ≤ (0 + total w e)^2 := by
  have eq : ((a-b : Nat) : Int) = (a : Int)-b := by omega
  have nn := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg (a-b))
  rw [Int.zero_add]
  unfold fails
  dsimp only
  split
  · next bad =>
      rw [Int.mul_one]
      rw [eq, Int.mul_sub] at nn ⊢
      rcases bad with hi | lo
      · exact lower_square _ _ (by omega) nn
      · have k := lower_square (-(total w e)) _ (by omega) nn
        grind
  · rw [Int.mul_zero]
    have z := lower_square (total w e) 0
    by_cases h0 : 0 ≤ total w e
    · simpa using z h0 (by decide)
    · have k := lower_square (-(total w e)) 0 (by omega) (by decide)
      grind

/-- If the second moment is at most twice the pilot bound, the fraction
of bad tickets is at most the reciprocal of the requested confidence factor. -/
theorem certificate (xs : List α) (e : α → Int) (q : List α → Int)
    (s : Int) (v a b m h : Nat) (hm : 0 < m) (hh : 0 < h)
    (center : total xs e = 0)
    (second : total xs (fun x => (e x)^2) = (xs.length : Int)*s)
    (cap : s ≤ 2*(v : Int)) (ok : adequate v a b m h)
    (budget : ∀ w : List α, w.length = m → (∀ x ∈ w, x ∈ xs) →
      -((m : Int)*b) ≤ q w ∧ q w ≤ (m : Int)*b) :
    (h : Int) * tickets xs m (fails m a e q) ≤ (xs.length : Int)^m := by
  have pm : 0 < (m : Int) := by omega
  have ph : 0 < (h : Int) := by omega
  have gap := ok.1
  have pd : 0 < ((a-b : Nat) : Int) := by omega
  have cut := weighted_le xs m (((m : Int)*(a-b : Nat))^2) (fails m a e q)
    (fun w => (0 + total w e)^2) (fun w len mem => error_event m a b e q w (budget w len mem) gap)
  rw [sum_squares xs m e s center second 0] at cut
  have arith := Int.ofNat_le.mpr ok.2
  simp only [Int.natCast_mul] at arith
  have rate : s * (h : Int) ≤ (m : Int)*(a-b : Nat)*(a-b : Nat) := by
    have := Int.mul_le_mul_of_nonneg_right cap (Int.le_of_lt ph)
    grind
  have bound := Int.mul_le_mul_of_nonneg_left rate
    (Int.mul_nonneg (Int.pow_nonneg (m := m) (Int.natCast_nonneg xs.length))
      (Int.natCast_nonneg m))
  apply Int.le_of_mul_le_mul_left _ (Int.pow_pos (m := 2) (Int.mul_pos pm pd))
  have risk := Int.mul_le_mul_of_nonneg_left cut (Int.natCast_nonneg h)
  grind

/-- Apply the exact sign variance from Chapters 46–47 to a fixed integral
matrix. The diagonal is arbitrary. The pilot need only dominate twice
the sum of the squares of the upper edges. -/
theorem sign_certificate (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (covers : ∀ edge ∈ es, Covers ids edge) (nd : es.Nodup)
    (q : List Probe → Int) (v a b m h : Nat) (hm : 0 < m) (hh : 0 < h)
    (cap : 2 * total es (fun edge => (w edge)^2) ≤ (v : Int))
    (ok : adequate v a b m h)
    (budget : ∀ zs : List Probe, zs.length = m → (∀ z ∈ zs, z ∈ ensemble ids) →
      -((m : Int)*b) ≤ q zs ∧ q zs ≤ (m : Int)*b) :
    let e := fun z => probe ids es d w z - total ids d
    0 < ((ensemble ids).length : Int)^m ∧
      (h : Int) * tickets (ensemble ids) m (fails m a e q) ≤ ((ensemble ids).length : Int)^m := by
  intro e
  constructor
  · rw [size]
    exact Int.pow_pos (Int.ofNat_lt.mpr (Nat.two_pow_pos _))
  apply certificate (ensemble ids) e q (4 * total es (fun edge => (w edge)^2))
    v a b m h hm hh _ _ _ ok budget
  · have eq : e = fun z => 1 * probe ids es d w z + (-(total ids d)) := by
      funext z
      simp [e, Int.sub_eq_add_neg]
    rw [eq, affine, unbiased ids es d w covers]
    grind
  · unfold e
    rw [variance ids es d w covers nd]
    grind
  · omega

def triangle : List Edge := [⟨0,1,by decide⟩, ⟨0,2,by decide⟩, ⟨1,2,by decide⟩]

/-- For the triangle with zero diagonal and unit edges the two-probe
certificate allows at most 32 failures, but exactly four tickets fail. -/
theorem triangle_count :
    let xs := ensemble [0,1,2]
    let e := probe [0,1,2] triangle (fun _ => 0) (fun _ => 1)
    let bad := fails 2 4 e (fun _ => 0)
    ¬ adequate 6 4 0 1 2 ∧ adequate 6 4 0 2 2 ∧
      tickets xs 2 (fun _ => 1) = 64 ∧ tickets xs 2 bad = 4 := by
  unfold adequate
  decide

end C26.ProbeRisk

#print axioms C26.ProbeRisk.population
#print axioms C26.ProbeRisk.sum_squares
#print axioms C26.ProbeRisk.weighted_le
#print axioms C26.ProbeRisk.error_event
#print axioms C26.ProbeRisk.certificate
#print axioms C26.ProbeRisk.sign_certificate
#print axioms C26.ProbeRisk.triangle_count
