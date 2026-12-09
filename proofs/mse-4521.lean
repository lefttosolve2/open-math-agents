import OMAStatements.S_mse_4521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4521.main := by
  intro x hx
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
    have hu : 1 / (1 + x ^ 2) * (1 + x ^ 2) = 1 := div_mul_cancel₀ 1 hpos.ne'
    rw [Real.cos_two_mul, Real.cos_sq_arctan, eq_div_iff hpos.ne']
    linear_combination 2 * hu
  rw [← h1, Real.arccos_cos]
  · have := Real.arctan_nonneg.mpr hx
    linarith
  · have := Real.arctan_lt_pi_div_two x
    linarith
