import OMAStatements.S_mse_963242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_963242.main := by
  intro G _ a
  constructor
  · intro h g
    calc g * a = g * a * g⁻¹ * g := (inv_mul_cancel_right (g * a) g).symm
      _ = a * g := by rw [h g]
  · intro h g
    rw [h g, mul_inv_cancel_right]
