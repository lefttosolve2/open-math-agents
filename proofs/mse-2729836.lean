import OMAStatements.S_mse_2729836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2729836.main := by
  intro a h0 hs
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.sqrt 2 - 1 := ⟨_, rfl⟩
  rw [← hL]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 := Real.sqrt_nonneg 2
  have hfix : L * (2 + L) = 1 := by
    rw [hL]
    linear_combination h2
  have hLpos : 0 < L := by
    rw [hL]
    nlinarith
  have hLle : L ≤ 1 / 2 := by
    rw [hL]
    nlinarith
  have hpos : ∀ n, 0 ≤ a n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ m ih =>
      rw [hs]
      exact div_nonneg zero_le_one (by linarith)
  have hstep : ∀ n, |a (n + 1) - L| ≤ 1 / 4 * |a n - L| := by
    intro n
    have han := hpos n
    have hd : (0 : ℝ) < 2 + a n := by linarith
    have e : a (n + 1) - L = -(a n - L) * L / (2 + a n) := by
      rw [hs n, eq_div_iff hd.ne', sub_mul, one_div, inv_mul_cancel₀ hd.ne']
      linear_combination (-1 : ℝ) * hfix
    rw [e, abs_div, abs_mul, abs_neg, abs_of_pos hLpos, abs_of_pos hd, div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hLle (abs_nonneg (a n - L)), mul_nonneg (abs_nonneg (a n - L)) han]
  have hbound : ∀ n, |a n - L| ≤ (1 / 4) ^ n * |a 0 - L| := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc |a (m + 1) - L| ≤ 1 / 4 * |a m - L| := hstep m
        _ ≤ 1 / 4 * ((1 / 4) ^ m * |a 0 - L|) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4) ^ (m + 1) * |a 0 - L| := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => (1 / 4 : ℝ) ^ n * |a 0 - L|) (fun n => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hbound n
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (|a 0 - L|)
    simpa using this
