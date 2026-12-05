import OMAStatements.S_mse_77642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_77642.main := by
  intro z hz
  have hs : Real.sin z = 2 * Real.sin (z / 2) * Real.cos (z / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hc : Real.cos z = 2 * Real.cos (z / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hcz : Real.cos (z / 2) ≠ 0 := by
    intro h
    apply hz
    rw [hs, h]
    ring
  have hsz : Real.sin (z / 2) ≠ 0 := by
    intro h
    apply hz
    rw [hs, h]
    ring
  have hp := Real.sin_sq_add_cos_sq (z / 2)
  have hd : 2 * Real.sin (z / 2) * Real.cos (z / 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hsz) hcz
  rw [Real.tan_eq_sin_div_cos, hs, hc]
  have e1 : Real.sin (z / 2) / Real.cos (z / 2)
      = (2 * Real.sin (z / 2) ^ 2) / (2 * Real.sin (z / 2) * Real.cos (z / 2)) := by
    rw [div_eq_div_iff hcz hd]
    ring
  rw [e1, ← add_div]
  congr 1
  linear_combination (-2) * hp
