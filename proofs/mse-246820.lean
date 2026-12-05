import OMAStatements.S_mse_246820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_246820.main := by
  intro θ hc
  have hp := Real.sin_sq_add_cos_sq θ
  rw [Real.tan_eq_sin_div_cos]
  have e1 : 1 / Real.cos θ - Real.cos θ = (1 - Real.cos θ ^ 2) / Real.cos θ := by
    rw [sub_div, pow_two, mul_div_assoc, div_self hc, mul_one]
  have e2 : Real.sin θ * (Real.sin θ / Real.cos θ) = Real.sin θ ^ 2 / Real.cos θ := by
    rw [pow_two, mul_div_assoc]
  rw [e1, e2]
  congr 1
  linarith
