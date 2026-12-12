import OMAStatements.S_mse_926606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_926606.main := by
  intro n x y
  have hy := norm_nonneg y
  have hxy := norm_nonneg (x + y)
  have tri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    have := norm_sub_le (x + y) y
    rwa [add_sub_cancel_right] at this
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hxy hy]
