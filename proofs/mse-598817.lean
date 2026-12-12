import OMAStatements.S_mse_598817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_598817.main := by
  intro G _ h a b
  calc a * b = (a * b)⁻¹ := h _
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [← h a, ← h b]
