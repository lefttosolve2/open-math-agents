import OMAStatements.S_mse_482356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482356.main := by
  intro S _ h a b
  calc a * b = (a * b)⁻¹ := (h _).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [h a, h b]
