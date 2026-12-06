import OMAStatements.S_mse_2733224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2733224.main := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa [one_div, inv_pow] using this
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
