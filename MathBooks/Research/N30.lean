import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N30

/-!
# Mathematical Fluid Dynamics

Research study draft · 2026

A finite-volume scheme updates the mass in each cell using
fluxes across its faces. Internal fluxes cancel when the cell
masses are summed. This draft proves that discrete conservation
identity over integer data. Continuum fluid equations, stability
and convergence require further analysis.
-/

/-!
# 1. Cell sums

A finite sequence of cell masses has a total obtained by adding
one cell at a time. The empty mesh has zero mass.

Exercise 1. Three cell masses sum to six.
-/
def total (u : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total u n + u n

theorem exercise_total : total (fun i => (i : Int) + 1) 3 = 6 := by decide

/-!
# 2. Additive updates

The total of two cell fields added pointwise is the sum of
their totals. This permits flux and source contributions to
be analyzed separately.

Exercise 2. Doubling a field doubles its total.
-/
theorem total_add (u v : Nat → Int) (n : Nat) :
    total (fun i => u i + v i) n = total u n + total v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem exercise_double (u : Nat → Int) (n : Nat) :
    total (fun i => u i + u i) n = total u n + total u n :=
  total_add _ _ _

/-!
# 3. Face differences

A cell has an incoming left face and an outgoing right face.
The net contribution is the difference of the two face fluxes.
Summing across consecutive cells cancels each interior face.

Exercise 3. The net contribution depends only on the boundary faces.
-/
def divergence (flux : Nat → Int) (i : Nat) : Int := flux i - flux (i+1)

theorem flux_balance (flux : Nat → Int) (n : Nat) :
    total (divergence flux) n = flux 0 - flux n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih, divergence]
    omega

theorem exercise_flux (flux : Nat → Int) (n : Nat) :
    total (divergence flux) n + flux n = flux 0 := by
  have h := flux_balance flux n
  omega

/-!
# 4. One time step

An update adds the net flux to the mass of each cell.
A time-step factor can be included in the supplied flux.

Exercise 4. The mass change equals the boundary flux difference.
-/
def update (u flux : Nat → Int) : Nat → Int :=
  fun i => u i + divergence flux i

theorem update_balance (u flux : Nat → Int) (n : Nat) :
    total (update u flux) n = total u n + (flux 0 - flux n) := by
  change total (fun i => u i + divergence flux i) n = _
  rw [total_add, flux_balance]

theorem exercise_update (u flux : Nat → Int) (n : Nat) :
    total (update u flux) n - total u n = flux 0 - flux n := by
  have h := update_balance u flux n
  omega

/-!
# 5. Closed boundaries

If the two boundary fluxes agree, the update preserves
the total mass. Zero flux at both ends is a special case.

Exercise 5. Equal boundary fluxes give conservation.
-/
theorem closed_mass (u flux : Nat → Int) (n : Nat)
    (h : flux 0 = flux n) : total (update u flux) n = total u n := by
  rw [update_balance, h]
  omega

theorem exercise_no_flux (u flux : Nat → Int) (n : Nat)
    (hl : flux 0 = 0) (hr : flux n = 0) :
    total (update u flux) n = total u n :=
  closed_mass _ _ _ (hl.trans hr.symm)

/-!
# 6. Sources

A source adds mass inside a cell. Its contribution remains
in the total even when the boundary fluxes cancel.

Exercise 6. The total source determines the net increase in a closed mesh.
-/
def updateSource (u flux source : Nat → Int) : Nat → Int :=
  fun i => update u flux i + source i

theorem source_balance (u flux source : Nat → Int) (n : Nat) :
    total (updateSource u flux source) n =
      total u n + (flux 0 - flux n) + total source n := by
  change total (fun i => update u flux i + source i) n = _
  rw [total_add, update_balance]

theorem exercise_source (u flux source : Nat → Int) (n : Nat)
    (h : flux 0 = flux n) :
    total (updateSource u flux source) n = total u n + total source n := by
  rw [source_balance, h]
  omega

/-!
# 7. Mesh concatenation

A mesh can be split into two consecutive pieces. The second
piece uses shifted cell indices. The shared face contributes
with opposite signs to the two flux balances.

Exercise 7. Split a five-cell mesh after two cells.
-/
theorem total_split (u : Nat → Int) (m n : Nat) :
    total u (m+n) = total u m + total (fun i => u (m+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total u (m+n) + u (m+n) =
      total u m + (total (fun i => u (m+i)) n + u (m+n))
    rw [ih]
    omega

theorem shared_face (a b c : Int) : (a-b) + (b-c) = a-c := by omega

theorem exercise_split (u : Nat → Int) :
    total u 5 = total u 2 + total (fun i => u (2+i)) 3 := total_split _ _ _

/-!
# 8. Multiple time steps

The flux may vary with time. If each step has matching
boundary values, conservation holds at every time level.

Exercise 8. Conservation extends over any number of steps.
-/
def trajectory (u : Nat → Int) (flux : Nat → Nat → Int) :
    Nat → Nat → Int
  | 0 => u
  | n+1 => update (trajectory u flux n) (flux n)

theorem trajectory_mass (u : Nat → Int) (flux : Nat → Nat → Int) (cells : Nat)
    (h : ∀ t, flux t 0 = flux t cells) (t : Nat) :
    total (trajectory u flux t) cells = total u cells := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change total (update (trajectory u flux t) (flux t)) cells = total u cells
    rw [closed_mass _ _ _ (h t), ih]

theorem exercise_trajectory (u : Nat → Int) (flux : Nat → Nat → Int) (n : Nat)
    (h : ∀ t, flux t 0 = flux t n) :
    total (trajectory u flux 3) n = total u n :=
  trajectory_mass _ _ _ h _

/-!
# 9. Two adjacent cells

The shared flux cancels even in the smallest mesh with an
interior face. This is the local conservation mechanism.

Exercise 9. Check cancellation across a shared face.
-/
theorem adjacent_balance (u v left middle right : Int) :
    (u + (left-middle)) + (v + (middle-right)) = u+v+(left-right) := by omega

theorem exercise_adjacent :
    (3 + (8-4) : Int) + (2 + (4-1)) = 3+2+(8-1) := by decide

/-!
# 10. Scope

Conservation is one property of a numerical scheme. A fluid
model also needs a constitutive flux, boundary conditions
and estimates for stability and convergence.

Exercise 10. Conservation is unaffected by a choice of interior flux.
-/
theorem exercise_conservation (u flux : Nat → Int) (n : Nat)
    (h : flux 0 = flux n) : total (update u flux) n = total u n :=
  closed_mass u flux n h

end N30
