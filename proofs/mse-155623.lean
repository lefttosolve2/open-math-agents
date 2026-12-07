import OMAStatements.S_mse_155623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155623.main := by
  show Filter.Tendsto _ _ (nhds ((0 : ℝ) ^ 2 * 0 / (0 ^ 2 + 0 ^ 2)))
  rw [show ((0 : ℝ) ^ 2 * 0 / (0 ^ 2 + 0 ^ 2)) = 0 by norm_num]
  have hg : Filter.Tendsto (fun p : ℝ × ℝ => |p.2|) (nhds (0, 0)) (nhds 0) := by
    have hc : Continuous (fun p : ℝ × ℝ => |p.2|) := continuous_abs.comp continuous_snd
    simpa using hc.tendsto ((0 : ℝ), (0 : ℝ))
  refine squeeze_zero_norm (fun p => ?_) hg
  obtain ⟨x, y⟩ := p
  dsimp only
  rw [Real.norm_eq_abs]
  rcases (show (0 : ℝ) ≤ x ^ 2 + y ^ 2 by positivity).eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    exact abs_nonneg _
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul, abs_of_nonneg (sq_nonneg x)]
    nlinarith [abs_nonneg y, mul_nonneg (abs_nonneg y) (sq_nonneg y)]
