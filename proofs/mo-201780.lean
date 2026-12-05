import OMAStatements.S_mo_201780
import Mathlib
open OMA.S_mo_201780

private theorem feas (x : ℝ) : feasible x ↔ -1 ≤ x ∧ x ≤ 0 := by
  have h : 0 < (x-4)^2+6 := by positivity
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha, le_of_not_gt fun hp => ?_⟩
    exact (not_lt_of_ge hb) (mul_pos hp h)
  · rintro ⟨ha,hb⟩
    exact ⟨ha, mul_nonpos_of_nonpos_of_nonneg hb h.le⟩

private theorem val (x : ℝ) (h : 0 ≤ x) : penalized x = x * ((x-4)^2+5) := by
  have hg : 0 ≤ g x := by unfold g; positivity
  unfold penalized
  rw [max_eq_right hg]
  unfold g
  ring

private theorem orig (x : ℝ) : GlobalMin (fun t => -t) feasible x ↔ x = 0 := by
  have h0 : feasible 0 := (feas _).mpr (by norm_num)
  constructor
  · rintro ⟨hx, h⟩
    have := h 0 h0
    obtain ⟨_, hb⟩ := (feas _).mp hx
    linarith
  · rintro rfl
    exact ⟨h0, fun y hy => neg_le_neg ((feas y).mp hy).2⟩

private theorem posval {x : ℝ} (hx : x ≠ 0) : 0 < penalized x := by
  rcases lt_or_gt_of_ne hx with h | h
  · unfold penalized
    linarith [le_max_left (0 : ℝ) (g x)]
  · rw [val x h.le]
    positivity

private theorem pen (x : ℝ) : GlobalMin penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
  have hz : penalized 0 = 0 := by norm_num [val]
  constructor
  · rintro ⟨_, h⟩
    by_contra hn
    have := h 0 (by norm_num)
    linarith [posval hn]
  · rintro rfl
    refine ⟨by norm_num, fun y _ => ?_⟩
    rcases eq_or_ne y 0 with rfl | hn
    · rfl
    · rw [hz]; exact (posval hn).le

theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  refine ⟨?_, fun x => (orig x).trans (pen x).symm, ?_⟩
  · rintro x ⟨hx, ε, he, h⟩
    apply (orig x).mpr
    obtain ⟨ha,hb⟩ := (feas _).mp hx
    by_contra hn
    have hn' : x < 0 := lt_of_le_of_ne hb hn
    let y := min 0 (x + ε/2)
    have hxy : x < y := lt_min hn' (by linarith)
    have hy : feasible y := (feas _).mpr ⟨ha.trans hxy.le, min_le_left _ _⟩
    have hab : |y-x| < ε := by
      rw [abs_of_pos (sub_pos.mpr hxy)]
      have : y ≤ x+ε/2 := min_le_right _ _
      linarith
    have := h y hy hab
    linarith
  · refine ⟨3, by norm_num, fun hg => ?_, 1, by norm_num, ?_⟩
    · have := (pen 3).mp hg
      norm_num at this
    · intro y _ hne hab
      have hy : 2 < y := by linarith [(abs_lt.mp hab).1]
      rw [val 3 (by norm_num), val y (by linarith)]
      have hsq : 0 < (y-3)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith [mul_pos hsq (sub_pos.mpr hy)]
