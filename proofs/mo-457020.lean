import OMAStatements.S_mo_457020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · apply Asymptotics.IsBigO.of_bound ((5 / 2) * 2 ^ (2 * k + 1))
    have h1 : ∀ᶠ r : ℝ in nhds 1, |r - 1| < 1 / 2 := by
      have hb := Metric.ball_mem_nhds (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
      filter_upwards [hb] with r hr
      simpa [Real.dist_eq] using hr
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin]
      with r hr hr1
    have hr' := abs_lt.mp hr
    have hr0 : 0 < r := by linarith [hr'.1]
    have hr_lo : 1 / 2 < r := by linarith [hr'.1]
    have hr_hi : r < 3 / 2 := by linarith [hr'.2]
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have habs : 0 < |r - 1| := abs_pos.mpr hne
    have hpow : (1 : ℝ) ≤ (2 * r) ^ (2 * k + 1) := one_le_pow₀ (by linarith)
    have hrpow : (0 : ℝ) < r ^ (2 * k + 1) := pow_pos hr0 _
    have h1r : 1 - r ^ 2 = -(r - 1) * (1 + r) := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1r, abs_div, abs_mul, abs_neg, abs_inv,
      abs_of_pos (show (0 : ℝ) < 1 + r by linarith), abs_of_pos hrpow,
      inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ habs (by positivity)]
    calc 1 * (|r - 1| * (1 + r)) = |r - 1| * (1 + r) := by ring
      _ ≤ |r - 1| * (5 / 2 * (2 * r) ^ (2 * k + 1)) := by
          apply mul_le_mul_of_nonneg_left _ habs.le
          nlinarith
      _ = 5 / 2 * 2 ^ (2 * k + 1) * r ^ (2 * k + 1) * |r - 1| := by
          rw [mul_pow]; ring
  · norm_num
  · rw [Set.mem_uIcc]
    left
    constructor <;> norm_num
