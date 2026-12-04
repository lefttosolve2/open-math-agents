import OMAStatements.S_mo_354779
import Mathlib

open OMA.S_mo_354779 in
theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c hpos
  constructor
  · intro h u v hu hv
    have h1 := h (u - v)
    have hle : ∑ i, (if 0 ≤ (u - v) i then aPlus i else aMinus i) * ((u - v) i) ^ 2 ≤
        ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have ha := (hpos i).1
      have hb := (hpos i).2
      have hui := hu i
      have hvi := hv i
      simp only [Pi.sub_apply]
      split_ifs with h0
      · nlinarith [mul_nonneg (mul_nonneg ha.le hvi) (by linarith : (0 : ℝ) ≤ 2 * u i - v i),
          mul_nonneg hb.le (sq_nonneg (v i))]
      · push Not at h0
        nlinarith [mul_nonneg (mul_nonneg hb.le hui) (by linarith : (0 : ℝ) ≤ 2 * v i - u i),
          mul_nonneg ha.le (sq_nonneg (u i))]
    linarith
  · intro h x
    have hx : x = (fun i => max (x i) 0) - (fun i => max (-x i) 0) := by
      funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (x i) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    have h1 := h (fun i => max (x i) 0) (fun i => max (-x i) 0)
      (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    rw [← hx] at h1
    have heq : ∑ i, (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2 =
        ∑ i, (aPlus i * (max (x i) 0) ^ 2 + aMinus i * (max (-x i) 0) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · push Not at h0
        rw [max_eq_right h0.le, max_eq_left (by linarith)]; ring
    linarith
