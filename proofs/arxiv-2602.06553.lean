import OMAStatements.S_arxiv_2602_06553

namespace OMA.S_arxiv_2602_06553

private def crossTerms (a b : ℕ) : List Term :=
  [⟨.pureZ, zPower 3⟩, ⟨.pureBase, ⟨a, 0, 0, 0⟩⟩,
    ⟨.pureBase, ⟨0, b, 0, 0⟩⟩, ⟨.pureBase, ⟨0, 0, 6, 0⟩⟩,
    ⟨.mixed, ⟨0, 0, 6, 2⟩⟩]

private def cross (a b dx dy : ℕ) : State :=
  ⟨crossTerms a b, ⟨dx, dy, 0, 0⟩⟩

private lemma cross_order (a b dx dy : ℕ) : order (cross a b dx dy) = 3 := by
  simp [order, cross, crossTerms, pureZ, zPower, Exp.mk.injEq]

private lemma cross_phase (a b dx dy : ℕ) : monomialPhase (cross a b dx dy) = false := by
  simp [monomialPhase, cross, crossTerms, zPower]

private lemma cross_leading (a b dx dy : ℕ) :
    leadingRank (cross a b dx dy) = 3 + 1 / 4 := by
  simp [leadingRank, cross_order, cross_phase]

private lemma cross_max_x (a b : ℕ) : pureMaximum (crossTerms a b) .x = a := by
  simp [pureMaximum, crossTerms, extract, setExponent, zPower, Exp.mk.injEq]

private lemma cross_max_y (a b : ℕ) : pureMaximum (crossTerms a b) .y = b := by
  simp [pureMaximum, crossTerms, extract, setExponent, zPower, Exp.mk.injEq]

private lemma cross_max_w (a b : ℕ) : pureMaximum (crossTerms a b) .w = 6 := by
  simp [pureMaximum, crossTerms, extract, setExponent, zPower, Exp.mk.injEq]

private lemma cross_center_x {a b dx dy : ℕ} (hab : b ≤ a) (ha : 6 ≤ a) :
    center (cross a b dx dy) = .x := by
  have h : a ≠ 0 := by omega
  simp [center, cross, cross_max_x, cross_max_y, cross_max_w, largestBase, hab, ha, h]

private lemma cross_center_y {a b dx dy : ℕ} (hab : a < b) (hb : 6 ≤ b) :
    center (cross a b dx dy) = .y := by
  have h : b ≠ 0 := by omega
  simp [center, cross, cross_max_x, cross_max_y, cross_max_w, largestBase,
    not_le_of_gt hab, hb, h]

private lemma cross_step_x {a b dx dy : ℕ} (hab : b ≤ a) (ha : 6 ≤ a) (hb : 0 < b) :
    step (cross a b dx dy) = cross (a - 3) b (dx + 3) 0 := by
  have h : a - 3 ≠ 0 := by omega
  unfold step
  rw [cross_center_x hab ha, cross_order]
  simp [cross, crossTerms, degree, extract, setExponent, zPower, h, Nat.ne_of_gt hb]

private lemma cross_step_y {a b dx dy : ℕ} (hab : a < b) (ha : 0 < a) (hb : 6 ≤ b) :
    step (cross a b dx dy) = cross a (b - 3) 0 (dy + 3) := by
  have h : b - 3 ≠ 0 := by omega
  unfold step
  rw [cross_center_y hab hb, cross_order]
  simp [cross, crossTerms, degree, extract, setExponent, zPower, h, Nat.ne_of_gt ha]

private lemma cross_weighted (a b dx dy : ℕ) :
    weightedOrder (cross a b dx dy) =
      min ((↑(a - dx) : ℝ) / 3) (min ((↑(b - dy) : ℝ) / 3) (min (6 / 3) (6 / 2))) := by
  rw [weightedOrder, cross_order]
  simp [cross, crossTerms, residual, zPower, Exp.mk.injEq]

private lemma advance {s : State} (k : ℕ) :
    next s k.succ = step (next s k) := rfl

/-- The first run keeps the boundary on x until the largest base power changes. -/
private lemma first_run {n : ℕ} (hn : 3 ≤ n) :
    ∀ k ≤ 2 * n + 1,
      next (initialState (crossTerms (9 * n) (3 * n))) k =
        cross (9 * n - 3 * k) (3 * n) (3 * k) 0 := by
  intro k
  induction k with
  | zero => simp [next, initialState, cross]
  | succ k ih =>
    intro hk
    have hk' : k ≤ 2 * n + 1 := by omega
    have h₁ : 3 * n ≤ 9 * n - 3 * k := by omega
    have h₂ : 6 ≤ 9 * n - 3 * k := by omega
    rw [advance, ih hk', cross_step_x h₁ h₂ (by omega)]
    congr 1

/-- Switching between y and x drops the old boundary component on each step. -/
private lemma alternating_run {n : ℕ} (hn : 4 ≤ n) :
    ∀ u ≤ n - 4,
      next (initialState (crossTerms (9 * n) (3 * n))) (2 * n + 1 + (2 * u + 1)) =
        cross (3 * n - 3 - 3 * u) (3 * n - 3 - 3 * u) 0 3 ∧
      next (initialState (crossTerms (9 * n) (3 * n))) (2 * n + 1 + (2 * u + 2)) =
        cross (3 * n - 6 - 3 * u) (3 * n - 3 - 3 * u) 3 0 := by
  intro u
  induction u with
  | zero =>
    intro _
    have hbase := first_run (show 3 ≤ n by omega) (2 * n + 1) le_rfl
    have hx : 9 * n - 3 * (2 * n + 1) = 3 * n - 3 := by omega
    rw [hx] at hbase
    have hy : 3 * n - 3 < 3 * n := by omega
    have hb : 6 ≤ 3 * n := by omega
    have ha : 0 < 3 * n - 3 := by omega
    have hx' : 6 ≤ 3 * n - 3 := by omega
    have he : next (initialState (crossTerms (9 * n) (3 * n))) (2 * n + 1 + 1) =
        cross (3 * n - 3) (3 * n - 3) 0 3 := by
      rw [advance, hbase, cross_step_y hy ha hb]
    constructor
    · simpa using he
    · simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
      change next _ (2 * n + 1 + 1).succ = _
      rw [advance, he, cross_step_x le_rfl hx' ha]
      congr 1
  | succ u ih =>
    intro hu
    obtain ⟨_, hprev⟩ := ih (by omega)
    have ha : 0 < 3 * n - 6 - 3 * u := by omega
    have hb : 6 ≤ 3 * n - 3 - 3 * u := by omega
    have hy : 3 * n - 6 - 3 * u < 3 * n - 3 - 3 * u := by omega
    have heq : 3 * n - 3 - 3 * u - 3 = 3 * n - 6 - 3 * u := by omega
    have heq' : 3 * n - 3 - 3 * u.succ = 3 * n - 6 - 3 * u := by omega
    have hindex : 2 * n + 1 + (2 * u.succ + 1) =
        (2 * n + 1 + (2 * u + 2)).succ := by omega
    have he : next (initialState (crossTerms (9 * n) (3 * n))) (2 * n + 1 + (2 * u.succ + 1)) =
        cross (3 * n - 3 - 3 * u.succ) (3 * n - 3 - 3 * u.succ) 0 3 := by
      rw [hindex, advance, hprev, cross_step_y hy ha hb, heq, heq']
    refine ⟨he, ?_⟩
    change next _ (2 * n + 1 + (2 * u.succ + 1)).succ = _
    rw [advance, he, cross_step_x le_rfl (by omega) (by omega)]
    congr 1
    omega

private lemma cross_focused {n : ℕ} (hn : 4 ≤ n) : Focused (crossTerms (9 * n) (3 * n)) := by
  have ha : 6 ≤ 9 * n := by omega
  have hb : 6 ≤ 3 * n := by omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t ht
    simp [crossTerms] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [degree] <;> omega
  · simp [baseAxes, cross_max_x, cross_max_y, cross_max_w, ha, hb]
  · intro a ha'
    simp [baseAxes] at ha'
    rcases ha' with rfl | rfl | rfl
    · rw [cross_max_x]
      exact ⟨3 * n, by omega⟩
    · simp [cross_max_y]
    · simp [cross_max_w]


private lemma cross_weighted_zero {a b dx dy : ℕ} (h : a ≤ dx) :
    weightedOrder (cross a b dx dy) = 0 := by
  rw [cross_weighted, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, min_eq_left]
  positivity

private lemma cross_weighted_pos {a b dx dy : ℕ} (ha : dx < a) (hb : dy < b) :
    0 < weightedOrder (cross a b dx dy) := by
  rw [cross_weighted]
  have ha' := Nat.sub_pos_of_lt ha
  have hb' := Nat.sub_pos_of_lt hb
  simp only [lt_min_iff]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private lemma rank_not_lt {s t : State} (he : leadingRank t = leadingRank s)
    (h : weightedOrder s < weightedOrder t) : ¬ RankLT (rank t) (rank s) := by
  rintro (hlead | ⟨_, hsecond | ⟨heq, _⟩⟩)
  · exact (not_lt_of_ge he.ge) hlead
  · exact (not_lt_of_gt h) hsecond
  · exact h.ne heq.symm

end OMA.S_arxiv_2602_06553

set_option maxHeartbeats 300000 in
open OMA.S_arxiv_2602_06553 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, _, h⟩
  let n := m + 4
  let k := 2 * n + 1
  let terms := crossTerms (9 * n) (3 * n)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hphase : ∀ i ≤ k, monomialPhase (next (initialState terms) i) = false := by
    intro i hi
    rw [first_run (show 3 ≤ n by omega) i hi, cross_phase]
  obtain ⟨j, hj, hjm, hbetter⟩ := h terms (cross_focused hn) k hphase
  have hpast : next (initialState terms) k = cross (9 * n - 3 * k) (3 * n) (3 * k) 0 :=
    first_run (show 3 ≤ n by omega) k le_rfl
  have hzero : weightedOrder (next (initialState terms) k) = 0 := by
    rw [hpast, cross_weighted_zero]
    dsimp [k]
    omega
  have hlead : leadingRank (next (initialState terms) k) = 3 + 1 / 4 := by
    rw [hpast, cross_leading]
  let u := (j - k - 1) / 2
  have hu : u ≤ n - 4 := by dsimp [u, n]; omega
  obtain ⟨hodd, heven⟩ := alternating_run hn u hu
  have hj' : j = k + (2 * u + 1) ∨ j = k + (2 * u + 2) := by
    dsimp [u]
    omega
  have hnow : leadingRank (next (initialState terms) j) = 3 + 1 / 4 ∧
      0 < weightedOrder (next (initialState terms) j) := by
    rcases hj' with hj' | hj'
    · rw [hj', show k = 2 * n + 1 from rfl, show terms = crossTerms (9 * n) (3 * n) from rfl,
        hodd]
      exact ⟨cross_leading .., cross_weighted_pos (by omega) (by omega)⟩
    · rw [hj', show k = 2 * n + 1 from rfl, show terms = crossTerms (9 * n) (3 * n) from rfl,
        heven]
      exact ⟨cross_leading .., cross_weighted_pos (by omega) (by omega)⟩
  have hstrict : weightedOrder (next (initialState terms) k) <
      weightedOrder (next (initialState terms) j) := by
    rw [hzero]
    exact hnow.2
  exact rank_not_lt (hnow.1.trans hlead.symm) hstrict (hbetter k le_rfl)
