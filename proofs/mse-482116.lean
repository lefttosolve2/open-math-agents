import OMAStatements.S_mse_482116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482116.main := by
  intro G _
  constructor
  · intro h a b
    have h1 := h b⁻¹ a⁻¹
    simpa [mul_inv_rev] using h1
  · intro h a b
    rw [mul_inv_rev]
    exact h b⁻¹ a⁻¹
