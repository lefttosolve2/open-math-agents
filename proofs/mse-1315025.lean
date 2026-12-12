import OMAStatements.S_mse_1315025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1315025.main := by
  have h1 : Real.sin (7 * Real.pi / 18) = Real.cos (Real.pi / 9) := by
    rw [← Real.sin_pi_div_two_sub]
    ring_nf
  rw [Real.sin_sq_eq_half_sub, h1, show 2 * (4 * Real.pi / 9) = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
  ring
