import OMAStatements.S_mse_1373359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1373359.main := by
  intro G _ h x y
  have e : y = x * y * x⁻¹ := h x y (x * y * x⁻¹) (by group)
  calc x * y = (x * y * x⁻¹) * x := by group
    _ = y * x := by rw [← e]
