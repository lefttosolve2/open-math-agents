import OMAStatements.S_mse_2168706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2168706.main := by
  have h1 : Real.cos (5 * Real.pi / 9) = Real.cos (2 * Real.pi / 3 - Real.pi / 9) := by
    congr 1
    ring
  have h2 : Real.cos (7 * Real.pi / 9) = Real.cos (2 * Real.pi / 3 + Real.pi / 9) := by
    congr 1
    ring
  have h3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rw [h1, h2, Real.cos_sub, Real.cos_add, h3]
  ring
