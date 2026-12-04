import OMAStatements.S_mse_823835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823835.main := by
  intro G _ h x y
  have h1 := h x y (x * y)⁻¹
  rw [mul_inv_cancel, isConj_one_right] at h1
  calc x * y = x * y * ((x * y)⁻¹ * y * x) := by rw [h1, mul_one]
    _ = y * x := by group
