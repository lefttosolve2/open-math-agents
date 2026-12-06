import OMAStatements.S_mse_1247110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1247110.main := by
  have h1 : Real.pi / 12 = Real.pi / 4 - Real.pi / 6 := by ring
  have h2 : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring
