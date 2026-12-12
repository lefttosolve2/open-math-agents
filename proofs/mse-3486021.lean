import OMAStatements.S_mse_3486021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3486021.main := by
  intro G _ a b
  exact ⟨a⁻¹ * b, mul_inv_cancel_left a b, fun y hy => eq_inv_mul_of_mul_eq hy⟩
