import C37

set_option warningAsError true

namespace C37.Coins

/-!
# Deployment with a finite menu of coins

Use one permitted fraction and a list of further choices to represent
a nonempty menu. The entries need not be sorted or distinct. A test at
each sign corner suffices for every coin, even when a pure policy is
unavailable. The menu is known before the adversary chooses a world.
-/

def legal (a : Rat) : Prop := 0 ≤ a ∧ a ≤ 1

def score (l u a : Rat) : Rat :=
  if -a*l ≤ (1-a)*u then (1-a)*u else -a*l

theorem score_le (l u a e : Rat) :
    score l u a ≤ e ↔ -a*l ≤ e ∧ (1-a)*u ≤ e := by
  unfold score
  split <;> grind

theorem exact_budget (l u a e : Rat) (ordered : l ≤ u) (coin : legal a) :
    OffCert l u a e ↔ score l u a ≤ e := by
  rw [offTests l u a e ordered coin.1 coin.2, score_le]

/-- Scan the menu from the right. In a tie retain the earlier entry. -/
def choose (l u first : Rat) : List Rat → Rat
  | [] => first
  | next :: tail =>
    let other := choose l u next tail
    if score l u first ≤ score l u other then first else other

theorem minimum (l u first : Rat) (tail : List Rat) :
    choose l u first tail ∈ first :: tail ∧
    ∀ b ∈ first :: tail, score l u (choose l u first tail) ≤ score l u b := by
  induction tail generalizing first with
  | nil =>
    simp only [choose, List.mem_singleton]
    exact ⟨True.intro, fun b h => h ▸ Rat.le_refl⟩
  | cons next tail ih =>
    obtain ⟨member, bound⟩ := ih next
    rw [choose]
    split
    · next cheaper =>
      refine ⟨List.mem_cons_self, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | inTail
      · exact Rat.le_refl
      · exact Rat.le_trans cheaper (bound b inTail)
    · next dearer =>
      refine ⟨List.mem_cons_of_mem _ member, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | inTail
      · exact Rat.le_of_lt (Rat.not_le.mp dearer)
      · exact bound b inTail

theorem interval_optimum (l u first : Rat) (tail : List Rat)
    (ordered : l ≤ u) (coins : ∀ a ∈ first :: tail, legal a) :
    let a := choose l u first tail
    a ∈ first :: tail ∧ legal a ∧ OffCert l u a (score l u a) ∧
      ∀ b ∈ first :: tail, ∀ e, OffCert l u b e → score l u a ≤ e := by
  obtain ⟨member, bound⟩ := minimum l u first tail
  have h := coins _ member
  refine ⟨member, h, (exact_budget _ _ _ _ ordered h).2 Rat.le_refl, ?_⟩
  intro b hb e he
  exact Rat.le_trans (bound b hb) ((exact_budget l u b e ordered (coins b hb)).1 he)

variable {I : Type}

/-- Only the old comparator in the minimizing world and the new
comparator in the maximizing world are needed. -/
theorem two_worlds (xs : List I) (r : OffBox I) (d : I → Rat)
    (a e : Rat) (coin : legal a) :
    OffWorlds xs r d a e ↔
      -a * offVal xs d (offBad r d) ≤ e ∧
      (1-a) * offVal xs d (offGood r d) ≤ e := by
  have ordered : offLow xs r d ≤ offHigh xs r d :=
    (offBracket xs r d _ (offCorners r d).1).2
  rw [offGame, offTests _ _ _ _ ordered coin.1 coin.2]
  rfl

/-- Return a deployment probability and the two tables used for the audit. -/
def decideMenu (xs : List I) (r : OffBox I) (d : I → Rat)
    (first : Rat) (tail : List Rat) : Rat × (I → Rat) × (I → Rat) :=
  (choose (offLow xs r d) (offHigh xs r d) first tail, offBad r d, offGood r d)

theorem menu_witnesses (xs : List I) (r : OffBox I) (d : I → Rat)
    (first : Rat) (tail : List Rat) (coins : ∀ a ∈ first :: tail, legal a) :
    let result := decideMenu xs r d first tail
    let a := result.1
    let x := result.2.1
    let y := result.2.2
    let price := score (offVal xs d x) (offVal xs d y) a
    a ∈ first :: tail ∧ legal a ∧ OffFits r x ∧ OffFits r y ∧
      OffWorlds xs r d a price ∧
      ∀ b ∈ first :: tail, ∀ e,
        -b * offVal xs d x ≤ e → (1-b) * offVal xs d y ≤ e → price ≤ e := by
  have ordered : offLow xs r d ≤ offHigh xs r d :=
    (offBracket xs r d _ (offCorners r d).1).2
  obtain ⟨member, ok, feasible, _⟩ := interval_optimum _ _ first tail ordered coins
  obtain ⟨x, y⟩ := offCorners r d
  refine ⟨member, ok, x, y, (offGame xs r d _ _).2 feasible, ?_⟩
  intro b hb e testX testY
  exact Rat.le_trans ((minimum _ _ first tail).2 b hb)
    ((score_le _ _ _ _).2 ⟨testX, testY⟩)

theorem nonnegative_score (l u a : Rat) (h : 0 ≤ l) (k : l ≤ u) (coin : legal a) :
    score l u a = (1-a)*u := by
  have old := Rat.mul_nonneg coin.1 h
  have new := Rat.mul_nonneg (show 0 ≤ 1-a by have := coin.2; grind) (Rat.le_trans h k)
  unfold score
  split <;> grind

theorem largest_permitted (l u first : Rat) (tail : List Rat)
    (h : 0 ≤ l) (k : l ≤ u) (pos : 0 < u)
    (coins : ∀ a ∈ first :: tail, legal a) :
    ∀ b ∈ first :: tail, b ≤ choose l u first tail := by
  intro b hb
  obtain ⟨member, bound⟩ := minimum l u first tail
  have comparison := bound b hb
  rw [nonnegative_score _ _ _ h k (coins _ member),
      nonnegative_score _ _ _ h k (coins _ hb)] at comparison
  have := Rat.le_of_mul_le_mul_right comparison pos
  grind

theorem positive_shortfall (l u a : Rat)
    (h : 0 ≤ l) (k : l ≤ u) (pos : 0 < u)
    (coin : legal a) (short : a < 1) : 0 < score l u a := by
  rw [nonnegative_score _ _ _ h k coin]
  exact Rat.mul_pos (by grind) pos

theorem crossing_gap (d u first : Rat) (tail : List Rat)
    (hd : 0 < d) (hu : 0 < u) (coins : ∀ a ∈ first :: tail, legal a) :
    let a := choose (-d) u first tail
    offPrice d u < score (-d) u a ↔ offCoin d u ∉ first :: tail := by
  dsimp only
  obtain ⟨member, _, valid, bound⟩ :=
    interval_optimum (-d) u first tail (by grind) coins
  constructor
  · intro strict present
    have := bound _ present _ (offUpper d u (by grind) (by grind) (by grind))
    exact Rat.not_le.mpr strict this
  · intro missing
    have lower := offLower d u _ _ (by grind) (by grind) (by grind) valid
    apply Rat.lt_of_le_of_ne lower
    intro equal
    rw [← equal] at valid
    rw [offUnique _ _ _ hd hu valid] at member
    exact missing member

/-! ## The interval from minus one to seven eighths -/

/-- The same seventeen deployment probabilities used by the experiment. -/
def grid : List Rat := (List.range 17).map fun (k : Nat) => (k : Rat) / 16

theorem grid_gap (a : Rat) (ha : a ∈ grid) :
    a ≤ 7/16 ∨ 1/2 ≤ a := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
  by_cases small : k ≤ 7
  · have h := Rat.natCast_le_natCast.mpr small
    rw [show ((7 : Nat) : Rat) = 7 by rfl] at h
    left
    grind
  · have h := Rat.natCast_le_natCast.mpr (show 8 ≤ k by omega)
    rw [show ((8 : Nat) : Rat) = 8 by rfl] at h
    right
    grind

theorem grid_legal (a : Rat) (ha : a ∈ grid) : legal a := by
  obtain ⟨k, h, rfl⟩ := List.mem_map.mp ha
  have n := List.mem_range.mp h
  have p := Rat.natCast_le_natCast.mpr (Nat.zero_le k)
  have q := Rat.natCast_le_natCast.mpr (show k ≤ 16 by omega)
  rw [show ((0 : Nat) : Rat) = 0 by rfl] at p
  rw [show ((16 : Nat) : Rat) = 16 by rfl] at q
  unfold legal
  grind

theorem grid_entry : (7/16 : Rat) ∈ grid := by
  unfold grid
  apply List.mem_map.mpr
  exact ⟨7, List.mem_range.mpr (by decide), rfl⟩

theorem grid_certificate :
    OffCert (-1) (7/8) (7/16) (63/128) := by
  apply (offTests _ _ _ _ (by grind) (by grind) (by grind)).2
  grind

theorem grid_lower (a e : Rat) (ha : a ∈ grid)
    (cert : OffCert (-1) (7/8) a e) : 63/128 ≤ e := by
  rcases grid_gap a ha with small | large
  · have := (cert (7/8) (by grind) Rat.le_refl).2
    grind
  · have := (cert (-1) Rat.le_refl (by grind)).1
    grind

theorem grid_unique (a : Rat) (ha : a ∈ grid)
    (cert : OffCert (-1) (7/8) a (63/128)) : a = 7/16 := by
  have := (cert (7/8) (by grind) Rat.le_refl).2
  have := (cert (-1) Rat.le_refl (by grind)).1
  rcases grid_gap a ha with small | large <;> grind

/-- The scan returns this exact coin for any ordering of this menu. -/
theorem grid_selection (first : Rat) (tail : List Rat)
    (same : ∀ a, a ∈ first :: tail ↔ a ∈ grid) :
    choose (-1) (7/8) first tail = 7/16 := by
  have valid (a : Rat) (h : a ∈ first :: tail) := grid_legal a ((same a).1 h)
  obtain ⟨member, coin, _, bound⟩ :=
    interval_optimum (-1) (7/8) first tail (by grind) valid
  apply grid_unique _ ((same _).1 member)
  apply (exact_budget _ _ _ _ (by grind) coin).2
  exact bound _ ((same _).2 grid_entry) _ grid_certificate

theorem unrestricted :
    offCoin 1 (7/8) = 7/15 ∧ offPrice 1 (7/8) = 7/15 ∧
    OffCert (-1) (7/8) (7/15) (7/15) ∧
    (∀ a e, OffCert (-1) (7/8) a e → 7/15 ≤ e) ∧
    (63/128 : Rat) - 7/15 = 49/1920 := by
  have coin : offCoin 1 (7/8) = 7/15 := by unfold offCoin; grind
  have price : offPrice 1 (7/8) = 7/15 := by unfold offPrice; rw [coin]; grind
  have h := offUpper 1 (7/8) (by grind) (by grind) (by grind)
  rw [coin,price] at h
  refine ⟨coin, price, h, ?_, by grind⟩
  intro a e cert
  rw [← price]
  exact offLower 1 (7/8) a e (by grind) (by grind) (by grind) cert

end C37.Coins
