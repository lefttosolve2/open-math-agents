import OMAStatements.S_mse_1001834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1001834.main := by
  intro m hm
  have h2 : 0 < m ^ 2 := by positivity
  have e : m + 4 / m ^ 2 = (m ^ 3 + 4) / m ^ 2 := by
    rw [eq_div_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
    ring
  rw [e, le_div_iff₀ h2]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (sq_nonneg (m - 2))]
