import OMAStatements.S_mse_1509145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1509145.main := by
  intro x y z h
  have hz : 1 + z ^ 2 = x ^ 2 + y ^ 2 := by linarith
  have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg z]
  have hsq : (x + y * z) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
    have e : (x + y * z) ^ 2 + (x * z - y) ^ 2 = (x ^ 2 + y ^ 2) * (1 + z ^ 2) := by ring
    rw [hz] at e
    nlinarith [sq_nonneg (x * z - y)]
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_le_of_sq_le_sq hsq hpos.le
