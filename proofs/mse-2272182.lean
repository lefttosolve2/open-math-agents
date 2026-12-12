import OMAStatements.S_mse_2272182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2272182.main := by
  rw [← Real.sin_sub, show 20 * Real.pi / 180 - 65 * Real.pi / 180 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
