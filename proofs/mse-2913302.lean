import OMAStatements.S_mse_2913302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2913302.main := by
  intro u h0 hs
  set φ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hsq : φ ^ 2 = φ + 1 := by
    rw [hφ]
    linear_combination (1 / 4 : ℝ) * h5
  have hφ1 : 3 / 2 < φ := by rw [hφ]; linarith
  have hφpos : 0 < φ := by linarith
  have hu1 : ∀ n, 1 ≤ u n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [hs]
      have := one_div_pos.mpr (show (0 : ℝ) < u k by linarith)
      linarith
  have step : ∀ n, |u (n + 1) - φ| ≤ 2 / 3 * |u n - φ| := by
    intro n
    have hun := hu1 n
    have hpos : 0 < u n * φ := mul_pos (by linarith) hφpos
    have hinv : 1 / u n * u n = 1 := one_div_mul_cancel (ne_of_gt (by linarith))
    have e : u (n + 1) - φ = (φ - u n) / (u n * φ) := by
      rw [hs, eq_div_iff (ne_of_gt hpos)]
      linear_combination φ * hinv - u n * hsq
    have hp : 3 / 2 ≤ u n * φ := by nlinarith
    rw [e, abs_div, abs_of_pos hpos, abs_sub_comm, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (u n - φ))]
  have hb : ∀ n, |u n - φ| ≤ (2 / 3) ^ n * |u 0 - φ| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have := step k
      nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (Real.norm_eq_abs _).le.trans (hb n)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_const |u 0 - φ|
