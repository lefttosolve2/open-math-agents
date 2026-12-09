import OMAStatements.S_mse_4018603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4018603.main := by
  intro a h0 hs
  have hpos : ∀ n, 1 ≤ a n := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    | succ m ih =>
      rw [hs]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * a m by linarith)
      nlinarith [Real.sqrt_nonneg (2 * a m)]
  have hstep : ∀ n, |a (n + 1) - 2| ≤ 2 / 3 * |a n - 2| := by
    intro n
    have han := hpos n
    have hs2 : Real.sqrt (2 * a n) ^ 2 = 2 * a n := Real.sq_sqrt (by linarith)
    have hs0 := Real.sqrt_nonneg (2 * a n)
    have hs1 : 1 ≤ Real.sqrt (2 * a n) := by nlinarith
    have hd : (0 : ℝ) < Real.sqrt (2 * a n) + 2 := by linarith
    have e : Real.sqrt (2 * a n) - 2 = 2 * (a n - 2) / (Real.sqrt (2 * a n) + 2) := by
      rw [eq_div_iff hd.ne']
      linear_combination hs2
    rw [hs n, e, abs_div, abs_mul, abs_two, abs_of_pos hd, div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (abs_nonneg (a n - 2))]
  have hbound : ∀ n, |a n - 2| ≤ (2 / 3) ^ n * |a 0 - 2| := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc |a (m + 1) - 2| ≤ 2 / 3 * |a m - 2| := hstep m
        _ ≤ 2 / 3 * ((2 / 3) ^ m * |a 0 - 2|) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 3) ^ (m + 1) * |a 0 - 2| := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => (2 / 3 : ℝ) ^ n * |a 0 - 2|) (fun n => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hbound n
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).mul_const (|a 0 - 2|)
    simpa using this
