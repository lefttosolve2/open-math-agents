import OMAStatements.S_mse_4260121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4260121.main := by
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg n)
