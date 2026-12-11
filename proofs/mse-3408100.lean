import OMAStatements.S_mse_3408100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3408100.main := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 * |p.2| ^ 3) :=
    (continuous_fst.pow 2).mul ((continuous_abs.comp continuous_snd).pow 3)
  have hg : Filter.Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 * |p.2| ^ 3) (nhds (0, 0)) (nhds 0) := by
    simpa using hc.tendsto (0, 0)
  refine squeeze_zero_norm (fun p => ?_) hg
  obtain ⟨x, y⟩ := p
  dsimp only
  rw [Real.norm_eq_abs]
  have hD : 0 ≤ x ^ 2 + y ^ 4 := by positivity
  rcases hD.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    positivity
  · have hx4 : |x ^ 4| = x ^ 4 := abs_of_nonneg (by positivity)
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul, hx4, abs_pow]
    have : 0 ≤ x ^ 2 * |y| ^ 3 * y ^ 4 := by positivity
    nlinarith [this]
