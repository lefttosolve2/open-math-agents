import OMAStatements.S_mse_1850320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1850320.main := by
  have e : Real.sin (15 * Real.pi / 8) = - Real.sin (Real.pi / 8) := by
    rw [show 15 * Real.pi / 8 = -(Real.pi / 8) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
  rw [e]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
