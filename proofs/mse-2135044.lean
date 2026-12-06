import OMAStatements.S_mse_2135044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2135044.main := by
  have c1 : Real.cos (2 * Real.pi / 9) = Real.cos (Real.pi / 9) ^ 2 - Real.sin (Real.pi / 9) ^ 2 := by
    rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.cos_two_mul']
  have c2 : Real.cos (4 * Real.pi / 9) = Real.cos (2 * Real.pi / 9) ^ 2 - Real.sin (2 * Real.pi / 9) ^ 2 := by
    rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.cos_two_mul']
  have c3 : Real.cos (8 * Real.pi / 9) = Real.cos (4 * Real.pi / 9) ^ 2 - Real.sin (4 * Real.pi / 9) ^ 2 := by
    rw [show 8 * Real.pi / 9 = 2 * (4 * Real.pi / 9) by ring, Real.cos_two_mul']
  have hsum : Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9) = Real.cos (Real.pi / 9) := by
    rw [Real.cos_add_cos, show (2 * Real.pi / 9 + 4 * Real.pi / 9) / 2 = Real.pi / 3 by ring,
      show (2 * Real.pi / 9 - 4 * Real.pi / 9) / 2 = -(Real.pi / 9) by ring, Real.cos_neg,
      Real.cos_pi_div_three]
    ring
  have h8 : Real.cos (8 * Real.pi / 9) = -Real.cos (Real.pi / 9) := by
    rw [show 8 * Real.pi / 9 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
  linarith
