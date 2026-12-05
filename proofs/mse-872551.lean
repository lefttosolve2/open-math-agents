import OMAStatements.S_mse_872551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_872551.main := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  have h2 := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at h2
  exact h2
